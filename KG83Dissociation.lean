import KG83OrderAction
import KG83Select
import KG83Cancel

namespace Kneser3.KG83.Katona

private def relabelSide (p : Orbit.Relabeling) (U : Side (TripleV 8)) :
    Side (TripleV 8) :=
  fun x => U (relabelTriple p.inverse x)

private theorem delta_relabelSide (p : Orbit.Relabeling) {U : Side (TripleV 8)}
    (h : DeltaLe1 U) : DeltaLe1 (relabelSide p U) := by
  intro x y z hx hy hz hxy hxz
  change disj3 x y = true at hxy
  change disj3 x z = true at hxz
  have he := h (relabelTriple p.inverse x) (relabelTriple p.inverse y)
    (relabelTriple p.inverse z) hx hy hz
    ((disj3_relabelTriple p.inverse x y).trans hxy)
    ((disj3_relabelTriple p.inverse x z).trans hxz)
  simpa only [relabelTriple_inverse_right] using congrArg (relabelTriple p) he

private theorem singleton_relabel (p : Orbit.Relabeling) (U : Side (TripleV 8))
    (a : TripleV 8) :
    SelectedSingleton (relabelSide p U) (relabelTriple p a) ↔ SelectedSingleton U a := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · simpa only [relabelSide, relabelTriple_inverse] using h.1
    · intro b hb
      have hb' : relabelSide p U (relabelTriple p b) := by
        simpa only [relabelSide, relabelTriple_inverse] using hb
      simpa only [disj3_relabelTriple] using h.2 (relabelTriple p b) hb'
  · intro h
    refine ⟨?_, ?_⟩
    · simpa only [relabelSide, relabelTriple_inverse] using h.1
    · intro b hb
      calc
        disj3 (relabelTriple p a) b =
            disj3 (relabelTriple p a) (relabelTriple p (relabelTriple p.inverse b)) :=
          congrArg (disj3 (relabelTriple p a)) (relabelTriple_inverse_right p b).symm
        _ = disj3 a (relabelTriple p.inverse b) := disj3_relabelTriple p _ _
        _ = false := h.2 _ hb

private theorem singles_reindex (p : Orbit.Relabeling) (U : Side (TripleV 8)) :
    ((singles U).map (relabelTriple p)).Perm (singles (relabelSide p U)) := by
  have hmap : ((singles U).map (relabelTriple p)).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact ((singles_sublist U).nodup T8_nodup).imp (fun hne he =>
      hne (by simpa only [relabelTriple_inverse] using congrArg (relabelTriple p.inverse) he))
  apply (List.perm_ext_iff_of_nodup hmap
    ((singles_sublist (relabelSide p U)).nodup T8_nodup)).mpr
  intro a
  constructor
  · intro ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    exact mem_singles.mpr ((singleton_relabel p U b).mpr (mem_singles.mp hb))
  · intro ha
    have he := relabelTriple_inverse_right p a
    refine List.mem_map.mpr ⟨relabelTriple p.inverse a, mem_singles.mpr ?_, he⟩
    apply (singleton_relabel p U (relabelTriple p.inverse a)).mp
    rw [he]
    exact mem_singles.mp ha

private theorem totalWeight_sum {A : Type} (w : A → Nat) (xs : List A) :
    totalWeight w xs = (xs.map w).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [totalWeight, ih]

private theorem totalWeight_reindex {A B : Type} (f : A → B) (w : B → Nat)
    {xs : List A} {ys : List B} (h : (xs.map f).Perm ys) :
    totalWeight (fun a => w (f a)) xs = totalWeight w ys := by
  simpa only [totalWeight_sum, List.map_map, Function.comp_def] using (h.map w).sum_nat

private theorem tot_indicator_eq_length {A : Type} (P : A → Prop) [DecidablePred P]
    (xs : List A) :
    tot xs (fun a => if P a then 1 else 0) = ((xs.filter (fun a => decide (P a))).length : Int) := by
  unfold tot
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases ha : P a <;> simp [ha, ih] <;> omega

private theorem size_eq_familyTriples_length (U : Side (TripleV 8)) :
    size (KG3 8) U = ((familyTriples U).length : Int) := by
  classical
  rw [size_dec U]
  exact tot_indicator_eq_length U T8

/-- The order average bounds the list of vertices of any induced family of maximum degree one. -/
theorem familyTriples_length_le (U : Side (TripleV 8)) (h : DeltaLe1 U) :
    (familyTriples U).length ≤ 21 := by
  let singleRef := t8 0 1 2
  let pairRef := (singleRef, t8 3 4 5)
  have hpRef : pairRef ∈ pairs8 := mem_pairs8.mpr (by decide)
  let selected := fun c => selectedObjects (relabelSide (positions c) U)
  refine Average.almostIntersecting_size_le_21_of_orders T8 pairs8
    (singles U) (selectedPairs U) (familyTriples U) ws wp selected singleRef pairRef
    T8_length pairs8_length
    (fun _ ha => (singles_sublist U).subset ha)
    (fun _ hb => (selectedPairs_sublist U).subset hb)
    (familyTriples_length h) ?_ ?_ (ws_reindex singleRef) (wp_reindex pairRef hpRef)
    ?_ ?_ ?_
  · intro c _
    exact (totalWeight_reindex _ singletonWeight (T8_reindex (positions c))).trans
      singletonWeight_total
  · intro c _
    exact (totalWeight_reindex _ pairWeight (pairs8_reindex (positions c))).trans
      pairWeight_total
  · intro c _
    exact selectedObjects_sublist (relabelSide (positions c) U)
  · intro c _
    exact selectedObjects_pairwise_compatible (delta_relabelSide (positions c) h)
  · intro c _
    have hs := totalWeight_reindex _ singletonWeight (singles_reindex (positions c) U)
    have hp := totalWeight_reindex _ pairWeight (selectedPairs_reindex (positions c) U)
    calc
      totalWeight (ws c) (singles U) + totalWeight (wp c) (selectedPairs U) =
          totalWeight singletonWeight (singles (relabelSide (positions c) U)) +
            totalWeight pairWeight (selectedPairs (relabelSide (positions c) U)) := by
        change totalWeight (fun a => singletonWeight (relabelTriple (positions c) a)) (singles U) +
          totalWeight (fun b => pairWeight (relabelPair (positions c) b)) (selectedPairs U) = _
        rw [hs, hp]
        rfl
      _ = totalWeight weight (selected c) := selectedObjects_weight _

/-- A family of triples on eight labels with induced disjointness degree at most one has size at most 21. -/
theorem dissociation (U : Side (TripleV 8)) (h : DeltaLe1 U) : size (KG3 8) U ≤ 21 := by
  rw [size_eq_familyTriples_length]
  have hlength := familyTriples_length_le U h
  omega

#print axioms familyTriples_length_le
#print axioms dissociation

end Kneser3.KG83.Katona
