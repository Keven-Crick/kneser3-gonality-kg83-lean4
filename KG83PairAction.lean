import KG83Action
import KG83Decompose

namespace Kneser3.KG83.Katona

private def sortPair (a b : TripleV 8) : TripleV 8 × TripleV 8 :=
  if tripleKey a < tripleKey b then (a, b) else (b, a)

/-- Relabel the endpoints and put the smaller key first. -/
def relabelPair (p : Orbit.Relabeling) (e : TripleV 8 × TripleV 8) :
    TripleV 8 × TripleV 8 :=
  sortPair (relabelTriple p e.1) (relabelTriple p e.2)

private theorem key_ne_of_disjoint {a b : TripleV 8} (h : disj3 a b = true) :
    tripleKey a ≠ tripleKey b := by
  intro hk
  change 64 * a.val.1.val + 8 * a.val.2.1.val + a.val.2.2.val =
    64 * b.val.1.val + 8 * b.val.2.1.val + b.val.2.2.val at hk
  have ha₂ := a.val.2.1.isLt
  have ha₃ := a.val.2.2.isLt
  have hb₂ := b.val.2.1.isLt
  have hb₃ := b.val.2.2.isLt
  have h₁ : a.val.1.val = b.val.1.val := by omega
  have h₂ : a.val.2.1.val = b.val.2.1.val := by omega
  have h₃ : a.val.2.2.val = b.val.2.2.val := by omega
  have he : a = b :=
    Subtype.ext (Prod.ext (Fin.ext h₁) (Prod.ext (Fin.ext h₂) (Fin.ext h₃)))
  subst b
  rw [show disj3 a a = false from (KG3 8).loop a] at h
  contradiction

private theorem sortPair_swap {a b : TripleV 8} (h : tripleKey a ≠ tripleKey b) :
    sortPair b a = sortPair a b := by
  rcases Nat.lt_or_gt_of_ne h with hab | hba
  · simp [sortPair, hab, Nat.lt_asymm hab]
  · simp [sortPair, hba, Nat.lt_asymm hba]

theorem relabelPair_mem_pairs8 (p : Orbit.Relabeling) {e : TripleV 8 × TripleV 8}
    (he : e ∈ pairs8) : relabelPair p e ∈ pairs8 := by
  obtain ⟨a, b⟩ := e
  have hd : disj3 (relabelTriple p a) (relabelTriple p b) = true :=
    (disj3_relabelTriple p a b).trans (mem_pairs8.mp he).2
  by_cases hk : tripleKey (relabelTriple p a) < tripleKey (relabelTriple p b)
  · simpa only [relabelPair, sortPair, Prod.fst, Prod.snd, if_pos hk] using
      (mem_pairs8.mpr ⟨hk, hd⟩)
  · have hs : tripleKey (relabelTriple p b) < tripleKey (relabelTriple p a) := by
      have hn := key_ne_of_disjoint hd
      omega
    have hr := ((KG3 8).symm (relabelTriple p b) (relabelTriple p a)).trans hd
    simpa only [relabelPair, sortPair, Prod.fst, Prod.snd, if_neg hk] using
      (mem_pairs8.mpr ⟨hs, hr⟩)

theorem relabelPair_inverse (p : Orbit.Relabeling) {e : TripleV 8 × TripleV 8}
    (he : e ∈ pairs8) : relabelPair p.inverse (relabelPair p e) = e := by
  obtain ⟨a, b⟩ := e
  have ⟨hab, hd⟩ := mem_pairs8.mp he
  by_cases hk : tripleKey (relabelTriple p a) < tripleKey (relabelTriple p b)
  · simp [relabelPair, sortPair, hk, relabelTriple_inverse, hab]
  · simp only [relabelPair, Prod.fst, Prod.snd, sortPair, if_neg hk,
      relabelTriple_inverse]
    change sortPair b a = (a, b)
    rw [sortPair_swap (key_ne_of_disjoint hd)]
    simp [sortPair, hab]

theorem relabelPair_inverse_right (p : Orbit.Relabeling) {e : TripleV 8 × TripleV 8}
    (he : e ∈ pairs8) : relabelPair p (relabelPair p.inverse e) = e := by
  exact relabelPair_inverse p.inverse he

theorem relabelPair_compose (p q : Orbit.Relabeling) {e : TripleV 8 × TripleV 8}
    (he : e ∈ pairs8) : relabelPair (p.compose q) e = relabelPair p (relabelPair q e) := by
  obtain ⟨a, b⟩ := e
  have hd : disj3 (relabelTriple p (relabelTriple q a))
      (relabelTriple p (relabelTriple q b)) = true := by
    rw [disj3_relabelTriple, disj3_relabelTriple]
    exact (mem_pairs8.mp he).2
  by_cases hk : tripleKey (relabelTriple q a) < tripleKey (relabelTriple q b)
  · simp [relabelPair, sortPair, hk, relabelTriple_compose]
  · change sortPair (relabelTriple (p.compose q) a) (relabelTriple (p.compose q) b) =
      relabelPair p (if tripleKey (relabelTriple q a) < tripleKey (relabelTriple q b)
        then (relabelTriple q a, relabelTriple q b) else (relabelTriple q b, relabelTriple q a))
    rw [if_neg hk, relabelTriple_compose, relabelTriple_compose]
    exact (sortPair_swap (key_ne_of_disjoint hd)).symm

private theorem nodup_map_relabelPair (p : Orbit.Relabeling)
    {l : List (TripleV 8 × TripleV 8)} (hl : l.Sublist pairs8) :
    (l.map (relabelPair p)).Nodup := by
  rw [List.Nodup, List.pairwise_map]
  refine List.Pairwise.imp_of_mem ?_ (hl.nodup pairs8_nodup)
  intro e f he hf hne h
  exact hne (by
    simpa only [relabelPair_inverse p (hl.subset he), relabelPair_inverse p (hl.subset hf)]
      using congrArg (relabelPair p.inverse) h)

theorem pairs8_reindex (p : Orbit.Relabeling) : (pairs8.map (relabelPair p)).Perm pairs8 := by
  apply (List.perm_ext_iff_of_nodup
    (nodup_map_relabelPair p (List.Sublist.refl pairs8)) pairs8_nodup).mpr
  intro e
  constructor
  · intro hm
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hm
    exact relabelPair_mem_pairs8 p hf
  · intro he
    exact List.mem_map.mpr
      ⟨relabelPair p.inverse e, relabelPair_mem_pairs8 p.inverse he,
        relabelPair_inverse_right p he⟩

private theorem mem_selectedPairs_iff {U : Side (TripleV 8)}
    {e : TripleV 8 × TripleV 8} :
    e ∈ selectedPairs U ↔ e ∈ pairs8 ∧ U e.1 ∧ U e.2 := by
  simp only [selectedPairs, List.mem_filter, decide_eq_true_eq]

private theorem relabelPair_mem_selectedPairs (p : Orbit.Relabeling) (U : Side (TripleV 8))
    {e : TripleV 8 × TripleV 8} (he : e ∈ pairs8) :
    relabelPair p e ∈ selectedPairs (fun x => U (relabelTriple p.inverse x)) ↔
      e ∈ selectedPairs U := by
  have hm := relabelPair_mem_pairs8 p he
  obtain ⟨a, b⟩ := e
  rw [mem_selectedPairs_iff, mem_selectedPairs_iff]
  simp only [he, hm, true_and]
  by_cases hk : tripleKey (relabelTriple p a) < tripleKey (relabelTriple p b)
  · simp [relabelPair, sortPair, hk, relabelTriple_inverse]
  · simp [relabelPair, sortPair, hk, relabelTriple_inverse, and_comm]

theorem selectedPairs_reindex (p : Orbit.Relabeling) (U : Side (TripleV 8)) :
    ((selectedPairs U).map (relabelPair p)).Perm
      (selectedPairs (fun x => U (relabelTriple p.inverse x))) := by
  apply (List.perm_ext_iff_of_nodup
    (nodup_map_relabelPair p (selectedPairs_sublist U))
    ((selectedPairs_sublist _).nodup pairs8_nodup)).mpr
  intro e
  constructor
  · intro hm
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hm
    exact (relabelPair_mem_selectedPairs p U (mem_selectedPairs_iff.mp hf).1).mpr hf
  · intro hm
    have he := (mem_selectedPairs_iff.mp hm).1
    have hf := relabelPair_mem_pairs8 p.inverse he
    have hi := relabelPair_inverse_right p he
    refine List.mem_map.mpr ⟨relabelPair p.inverse e, ?_, hi⟩
    exact (relabelPair_mem_selectedPairs p U hf).mp (hi.symm ▸ hm)

#print axioms relabelPair
#print axioms relabelPair_mem_pairs8
#print axioms relabelPair_inverse
#print axioms relabelPair_inverse_right
#print axioms relabelPair_compose
#print axioms pairs8_reindex
#print axioms selectedPairs_reindex

end Kneser3.KG83.Katona
