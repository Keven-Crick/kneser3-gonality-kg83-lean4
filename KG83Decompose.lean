import KG83Counts

namespace Kneser3.KG83.Katona

/-- A member of the family with no disjoint neighbor in the family. -/
def SelectedSingleton (U : Side (TripleV 8)) (a : TripleV 8) : Prop :=
  U a ∧ ∀ b, U b → disj3 a b = false

/-- The increasing-key representative of an edge in the induced disjointness graph. -/
def SelectedPair (U : Side (TripleV 8)) (a b : TripleV 8) : Prop :=
  U a ∧ U b ∧ tripleKey a < tripleKey b ∧ disj3 a b = true

noncomputable def familyTriples (U : Side (TripleV 8)) : List (TripleV 8) := by
  classical
  exact T8.filter (fun a => decide (U a))

noncomputable def singles (U : Side (TripleV 8)) : List (TripleV 8) := by
  classical
  exact T8.filter (fun a => decide (SelectedSingleton U a))

noncomputable def selectedPairs (U : Side (TripleV 8)) : List (TripleV 8 × TripleV 8) := by
  classical
  exact pairs8.filter (fun p => decide (U p.1 ∧ U p.2))

theorem mem_familyTriples {U : Side (TripleV 8)} {a : TripleV 8} :
    a ∈ familyTriples U ↔ U a := by
  simp only [familyTriples, List.mem_filter, decide_eq_true_eq, T8_full, true_and]

theorem mem_singles {U : Side (TripleV 8)} {a : TripleV 8} :
    a ∈ singles U ↔ SelectedSingleton U a := by
  simp only [singles, List.mem_filter, decide_eq_true_eq, T8_full, true_and]

theorem mem_selectedPairs {U : Side (TripleV 8)} {a b : TripleV 8} :
    (a, b) ∈ selectedPairs U ↔ SelectedPair U a b := by
  simp only [selectedPairs, List.mem_filter, decide_eq_true_eq, mem_pairs8, SelectedPair]
  exact ⟨fun h => ⟨h.2.1, h.2.2, h.1.1, h.1.2⟩,
    fun h => ⟨⟨h.2.2.1, h.2.2.2⟩, h.1, h.2.1⟩⟩

theorem singles_sublist (U : Side (TripleV 8)) : (singles U).Sublist T8 :=
  List.filter_sublist

theorem selectedPairs_sublist (U : Side (TripleV 8)) :
    (selectedPairs U).Sublist pairs8 :=
  List.filter_sublist

noncomputable def components (U : Side (TripleV 8)) : List Object :=
  (singles U).map Object.singleton ++ (selectedPairs U).map (fun p => Object.pair p.1 p.2)

def componentVertices : Object → List (TripleV 8)
  | .singleton a => [a]
  | .pair a b => [a, b]

def SelectedComponent (U : Side (TripleV 8)) : Object → Prop
  | .singleton a => SelectedSingleton U a
  | .pair a b => SelectedPair U a b

theorem mem_components {U : Side (TripleV 8)} {c : Object} :
    c ∈ components U ↔ SelectedComponent U c := by
  constructor
  · intro hc
    rcases List.mem_append.mp hc with hs | hp
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hs
      exact mem_singles.mp ha
    · obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.mp hp
      exact mem_selectedPairs.mp hab
  · cases c with
    | singleton a =>
      intro ha
      exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨a, mem_singles.mpr ha, rfl⟩))
    | pair a b =>
      intro hab
      exact List.mem_append.mpr
        (Or.inr (List.mem_map.mpr ⟨(a, b), mem_selectedPairs.mpr hab, rfl⟩))

private theorem disjoint_symm {a b : TripleV 8} (h : disj3 a b = true) :
    disj3 b a = true :=
  ((KG3 8).symm b a).trans h

private theorem eq_of_tripleKey_eq {a b : TripleV 8} (h : tripleKey a = tripleKey b) :
    a = b := by
  change 64 * a.val.1.val + 8 * a.val.2.1.val + a.val.2.2.val =
    64 * b.val.1.val + 8 * b.val.2.1.val + b.val.2.2.val at h
  have ha₂ := a.val.2.1.isLt
  have ha₃ := a.val.2.2.isLt
  have hb₂ := b.val.2.1.isLt
  have hb₃ := b.val.2.2.isLt
  have h₁ : a.val.1.val = b.val.1.val := by omega
  have h₂ : a.val.2.1.val = b.val.2.1.val := by omega
  have h₃ : a.val.2.2.val = b.val.2.2.val := by omega
  exact Subtype.ext (Prod.ext (Fin.ext h₁) (Prod.ext (Fin.ext h₂) (Fin.ext h₃)))

private theorem component_inside {U : Side (TripleV 8)} {c : Object}
    (hc : SelectedComponent U c) {x : TripleV 8} (hx : x ∈ componentVertices c) : U x := by
  cases c with
  | singleton a =>
    have ha : x = a := by simpa [componentVertices] using hx
    exact ha.symm ▸ hc.1
  | pair a b =>
    have hab : x = a ∨ x = b := by simpa [componentVertices] using hx
    rcases hab with rfl | rfl
    · exact hc.1
    · exact hc.2.1

private theorem component_related {U : Side (TripleV 8)} {c : Object}
    (hc : SelectedComponent U c) {x y : TripleV 8}
    (hx : x ∈ componentVertices c) (hy : y ∈ componentVertices c) :
    x = y ∨ disj3 x y = true := by
  cases c with
  | singleton a =>
    have hxa : x = a := by simpa [componentVertices] using hx
    have hya : y = a := by simpa [componentVertices] using hy
    exact Or.inl (hxa.trans hya.symm)
  | pair a b =>
    have hxy : x = a ∨ x = b := by simpa [componentVertices] using hx
    have hyx : y = a ∨ y = b := by simpa [componentVertices] using hy
    rcases hxy with rfl | rfl <;> rcases hyx with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr hc.2.2.2
    · exact Or.inr (disjoint_symm hc.2.2.2)
    · exact Or.inl rfl

private theorem component_closed {U : Side (TripleV 8)} (hU : DeltaLe1 U)
    {c : Object} (hc : SelectedComponent U c) {x y : TripleV 8}
    (hx : x ∈ componentVertices c) (hy : U y) (hxy : disj3 x y = true) :
    y ∈ componentVertices c := by
  cases c with
  | singleton a =>
    have hxa : x = a := by simpa [componentVertices] using hx
    subst x
    exact (Bool.false_ne_true ((hc.2 y hy).symm.trans hxy)).elim
  | pair a b =>
    have hab : x = a ∨ x = b := by simpa [componentVertices] using hx
    rcases hab with rfl | rfl
    · have h := hU x y b hc.1 hy hc.2.1 hxy hc.2.2.2
      simp [componentVertices, h]
    · have h := hU x y a hc.2.1 hy hc.1 hxy (disjoint_symm hc.2.2.2)
      simp [componentVertices, h]

private theorem component_eq_of_vertices {U : Side (TripleV 8)} {c d : Object}
    (hc : SelectedComponent U c) (hd : SelectedComponent U d)
    (h : ∀ x, x ∈ componentVertices c ↔ x ∈ componentVertices d) :
    c = d := by
  cases c with
  | singleton a =>
    cases d with
    | singleton b =>
      have hab : a = b := by simpa [componentVertices] using (h a).mp (by simp [componentVertices])
      cases hab
      rfl
    | pair b c =>
      have hb : b = a := by simpa [componentVertices] using (h b).mpr (by simp [componentVertices])
      have hc' : c = a := by simpa [componentVertices] using (h c).mpr (by simp [componentVertices])
      have hk := hd.2.2.1
      rw [hb, hc'] at hk
      exact (Nat.lt_irrefl _ hk).elim
  | pair a b =>
    cases d with
    | singleton c =>
      have ha : a = c := by simpa [componentVertices] using (h a).mp (by simp [componentVertices])
      have hb : b = c := by simpa [componentVertices] using (h b).mp (by simp [componentVertices])
      have hk := hc.2.2.1
      rw [ha, hb] at hk
      exact (Nat.lt_irrefl _ hk).elim
    | pair c d =>
      have ha : a = c ∨ a = d := by
        simpa [componentVertices] using (h a).mp (by simp [componentVertices])
      have hb : b = c ∨ b = d := by
        simpa [componentVertices] using (h b).mp (by simp [componentVertices])
      have hab := hc.2.2.1
      have hcd := hd.2.2.1
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (Nat.lt_irrefl _ hab).elim
      · rfl
      · exact (Nat.lt_asymm hab hcd).elim
      · exact (Nat.lt_irrefl _ hab).elim

private theorem component_eq_of_common {U : Side (TripleV 8)} (hU : DeltaLe1 U)
    {c d : Object} (hc : SelectedComponent U c) (hd : SelectedComponent U d)
    {x : TripleV 8} (hxc : x ∈ componentVertices c) (hxd : x ∈ componentVertices d) :
    c = d := by
  apply component_eq_of_vertices hc hd
  intro y
  constructor
  · intro hy
    rcases component_related hc hxc hy with rfl | hxy
    · exact hxd
    · exact component_closed hU hd hxd (component_inside hc hy) hxy
  · intro hy
    rcases component_related hd hxd hy with rfl | hxy
    · exact hxc
    · exact component_closed hU hc hxc (component_inside hd hy) hxy

/-- Every member occurs in a selected component. -/
theorem exists_component {U : Side (TripleV 8)} {a : TripleV 8} (ha : U a) :
    ∃ c ∈ components U, a ∈ componentVertices c := by
  classical
  by_cases hn : ∃ b, U b ∧ disj3 a b = true
  · obtain ⟨b, hb, hab⟩ := hn
    have hk : tripleKey a ≠ tripleKey b := by
      intro he
      have heq := eq_of_tripleKey_eq he
      subst b
      have hl : disj3 a a = false := (KG3 8).loop a
      rw [hl] at hab
      contradiction
    rcases Nat.lt_or_gt_of_ne hk with hlt | hgt
    · exact ⟨.pair a b, mem_components.mpr ⟨ha, hb, hlt, hab⟩, by simp [componentVertices]⟩
    · exact ⟨.pair b a, mem_components.mpr ⟨hb, ha, hgt, disjoint_symm hab⟩,
        by simp [componentVertices]⟩
  · refine ⟨.singleton a, mem_components.mpr ⟨ha, ?_⟩, by simp [componentVertices]⟩
    intro b hb
    cases h : disj3 a b with
    | false => rfl
    | true => exact (hn ⟨b, hb, h⟩).elim

theorem component_unique {U : Side (TripleV 8)} (hU : DeltaLe1 U)
    {c d : Object} (hc : c ∈ components U) (hd : d ∈ components U)
    {a : TripleV 8} (ha : a ∈ componentVertices c) (hb : a ∈ componentVertices d) :
    c = d :=
  component_eq_of_common hU (mem_components.mp hc) (mem_components.mp hd) ha hb

private theorem components_nodup (U : Side (TripleV 8)) : (components U).Nodup := by
  rw [components, List.Nodup, List.pairwise_append]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.pairwise_map]
    exact ((singles_sublist U).nodup T8_nodup).imp (fun h he => h (Object.singleton.inj he))
  · rw [List.pairwise_map]
    apply ((selectedPairs_sublist U).nodup pairs8_nodup).imp
    intro p q hpq he
    obtain ⟨h₁, h₂⟩ := Object.pair.inj he
    exact hpq (Prod.ext h₁ h₂)
  · intro c hc d hd
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hc
    obtain ⟨⟨b, e⟩, _, rfl⟩ := List.mem_map.mp hd
    intro he
    cases he

/-- Distinct selected components have no disjoint triples across them. -/
theorem cross_component_intersection {U : Side (TripleV 8)} (hU : DeltaLe1 U)
    {c d : Object} (hc : c ∈ components U) (hd : d ∈ components U) (hne : c ≠ d)
    {a b : TripleV 8} (ha : a ∈ componentVertices c) (hb : b ∈ componentVertices d) :
    disj3 a b = false := by
  cases h : disj3 a b with
  | false => rfl
  | true =>
    have hbc := component_closed hU (mem_components.mp hc) ha
      (component_inside (mem_components.mp hd) hb) h
    exact (hne (component_unique hU hc hd hbc hb)).elim

/-- The intersection contains a ground element for every cross-component choice. -/
theorem cross_component_shared_point {U : Side (TripleV 8)} (hU : DeltaLe1 U)
    {c d : Object} (hc : c ∈ components U) (hd : d ∈ components U) (hne : c ≠ d)
    {a b : TripleV 8} (ha : a ∈ componentVertices c) (hb : b ∈ componentVertices d) :
    ∃ i : Fin 8, has1 a i ∧ has1 b i := by
  classical
  by_cases hm : ∃ i : Fin 8, has1 a i ∧ has1 b i
  · exact hm
  · have hadd := cross_component_intersection hU hc hd hne ha hb
    have he : disj3 a b = true := (edge3_iff a b).mpr
      ⟨fun h => hm ⟨a.val.1, Or.inl rfl, h⟩,
        fun h => hm ⟨a.val.2.1, Or.inr (Or.inl rfl), h⟩,
        fun h => hm ⟨a.val.2.2, Or.inr (Or.inr rfl), h⟩⟩
    exact (Bool.false_ne_true (hadd.symm.trans he)).elim

theorem components_pairwise_intersection {U : Side (TripleV 8)} (hU : DeltaLe1 U) :
    (components U).Pairwise (fun c d =>
      ∀ a ∈ componentVertices c, ∀ b ∈ componentVertices d, disj3 a b = false) := by
  refine List.Pairwise.imp_of_mem ?_ (components_nodup U)
  intro c d hc hd hne a ha b hb
  exact cross_component_intersection hU hc hd hne ha hb

private theorem component_compatible {c d : Object}
    (h : ∀ a ∈ componentVertices c, ∀ b ∈ componentVertices d, disj3 a b = false) :
    compatible c d = true := by
  cases c with
  | singleton a =>
    cases d with
    | singleton b =>
      change (!disj3 a b) = true
      rw [h a (by simp [componentVertices]) b (by simp [componentVertices])] <;> rfl
    | pair b c =>
      change ((!disj3 a b) && (!disj3 a c)) = true
      rw [h a (by simp [componentVertices]) b (by simp [componentVertices]),
        h a (by simp [componentVertices]) c (by simp [componentVertices])] <;> rfl
  | pair a b =>
    cases d with
    | singleton c =>
      change ((!disj3 a c) && (!disj3 b c)) = true
      rw [h a (by simp [componentVertices]) c (by simp [componentVertices]),
        h b (by simp [componentVertices]) c (by simp [componentVertices])] <;> rfl
    | pair c d =>
      change ((!disj3 a c) && (!disj3 a d) && (!disj3 b c) && (!disj3 b d)) = true
      rw [h a (by simp [componentVertices]) c (by simp [componentVertices]),
        h a (by simp [componentVertices]) d (by simp [componentVertices]),
        h b (by simp [componentVertices]) c (by simp [componentVertices]),
        h b (by simp [componentVertices]) d (by simp [componentVertices])] <;> rfl

theorem components_pairwise_compatible {U : Side (TripleV 8)} (hU : DeltaLe1 U) :
    (components U).Pairwise (fun c d => compatible c d = true) :=
  (components_pairwise_intersection hU).imp component_compatible

/-- Flattening the selected components lists every member exactly once. -/
theorem familyTriples_perm_components {U : Side (TripleV 8)} (hU : DeltaLe1 U) :
    (familyTriples U).Perm ((components U).flatMap componentVertices) := by
  have hf : (familyTriples U).Nodup := by
    unfold familyTriples
    exact List.Sublist.nodup List.filter_sublist T8_nodup
  have hc : ((components U).flatMap componentVertices).Nodup := by
    rw [List.Nodup, List.pairwise_flatMap]
    constructor
    · intro c hm
      have hs := mem_components.mp hm
      cases c with
      | singleton a => simp [componentVertices]
      | pair a b =>
        have hne : a ≠ b := by
          intro h
          subst b
          exact Nat.lt_irrefl _ hs.2.2.1
        simp [componentVertices, hne]
    · refine List.Pairwise.imp_of_mem ?_ (components_nodup U)
      intro c d hcm hdm hne a ha b hb he
      subst b
      exact hne (component_unique hU hcm hdm ha hb)
  apply (List.perm_ext_iff_of_nodup hf hc).mpr
  intro a
  rw [mem_familyTriples, List.mem_flatMap]
  exact ⟨exists_component, fun ⟨c, hm, ha⟩ => component_inside (mem_components.mp hm) ha⟩

theorem familyTriples_length {U : Side (TripleV 8)} (hU : DeltaLe1 U) :
    (familyTriples U).length = (singles U).length + 2 * (selectedPairs U).length := by
  have hs (l : List (TripleV 8)) :
      ((l.map Object.singleton).flatMap componentVertices).length = l.length := by
    induction l with
    | nil => rfl
    | cons a l ih => simp [List.flatMap_cons, componentVertices, ih]
  have hp (l : List (TripleV 8 × TripleV 8)) :
      ((l.map (fun p => Object.pair p.1 p.2)).flatMap componentVertices).length =
        2 * l.length := by
    induction l with
    | nil => rfl
    | cons p l ih =>
      simp only [List.map_cons, List.flatMap_cons, componentVertices, List.length_append,
        List.length_cons, List.length_nil, ih]
      omega
  calc
    (familyTriples U).length = ((components U).flatMap componentVertices).length :=
      (familyTriples_perm_components hU).length_eq
    _ = (singles U).length + 2 * (selectedPairs U).length := by
      rw [components, List.flatMap_append, List.length_append, hs, hp]

#print axioms SelectedSingleton
#print axioms SelectedPair
#print axioms mem_familyTriples
#print axioms mem_singles
#print axioms mem_selectedPairs
#print axioms singles_sublist
#print axioms selectedPairs_sublist
#print axioms mem_components
#print axioms exists_component
#print axioms component_unique
#print axioms cross_component_intersection
#print axioms cross_component_shared_point
#print axioms components_pairwise_intersection
#print axioms components_pairwise_compatible
#print axioms familyTriples_perm_components
#print axioms familyTriples_length

end Kneser3.KG83.Katona
