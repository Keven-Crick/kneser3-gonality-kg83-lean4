import KG83RootAction

namespace Kneser3.KG83

private abbrev Vertex := TripleV 8

private def isRoot (x : Vertex) : Bool :=
  decide (x = t8 3 4 5 ∨ x = t8 0 1 2 ∨ x = t8 3 6 7)

private def meetsPath (x : Vertex) : Bool :=
  decide (disj3 (t8 3 4 5) x = false ∧ disj3 (t8 0 1 2) x = false ∧
    disj3 (t8 3 6 7) x = false)

private def hasThree (x : Vertex) : Bool :=
  decide ((3 : Fin 8) = x.val.1 ∨ (3 : Fin 8) = x.val.2.1 ∨
    (3 : Fin 8) = x.val.2.2)

private def roots : List Vertex := T8.filter isRoot
private def withThree (x : Vertex) : Bool := meetsPath x && hasThree x
private def withoutThree (x : Vertex) : Bool := meetsPath x && !hasThree x
private def leftCandidates : List Vertex := T8.filter withoutThree
private def rightCandidates : List Vertex := T8.filter withThree

private def edgeWeight (x y : Vertex) : Int :=
  if disj3 x y = true then 1 else 0

private theorem roots_length : roots.length = 3 := by decide +kernel
private theorem left_length : leftCandidates.length = 12 := by decide +kernel
private theorem right_length : rightCandidates.length = 15 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem leftDegrees :
    leftCandidates.all (fun x => decide (tot rightCandidates (edgeWeight x) = 5)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rightDegrees :
    rightCandidates.all (fun y => decide (tot leftCandidates (fun x => edgeWeight x y) ≤ 4)) =
      true := by
  decide +kernel

private theorem tot_filter_mask (xs : List Vertex) (p : Vertex → Bool) (f : Vertex → Int) :
    tot (xs.filter p) f = tot xs (fun x => if p x = true then f x else 0) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hp : p x <;> simp [List.filter_cons, hp, tcons, ih]

open Classical in
private theorem selectedDegree (U : Side Vertex) (deg2 : MaxDegreeTwo U)
    (x : Vertex) (hx : U x) :
    tot rightCandidates (fun y => if U y then edgeWeight x y else 0) ≤ 2 := by
  classical
  let P : Vertex → Prop := fun y => U y ∧ disj3 x y = true
  have cap : tot T8 (fun y => bit (P y)) ≤ 2 := by
    apply Classical.byContradiction
    intro h
    obtain ⟨b, _, hb⟩ := exists_of_tot_bit_pos (L := T8) (P := P) (by omega)
    obtain ⟨c, d, hcb, hdb, hcd, hc, hd⟩ :=
      exists_two_ne_of_tot_bit_ge3 (P := P) T8_nodup T8_full (show 3 ≤ tot T8 (fun y => bit (P y)) by omega) b
    exact deg2 ⟨hx, hb.1, hb.2⟩ ⟨hx, hc.1, hc.2⟩ ⟨hx, hd.1, hd.2⟩
      (Ne.symm hcb) (Ne.symm hdb) hcd
  apply Int.le_trans _ cap
  rw [rightCandidates, tot_filter_mask]
  apply tle
  intro y
  by_cases hw : withThree y = true <;> by_cases hu : U y <;>
    by_cases he : disj3 x y = true <;> simp [hw, hu, he, P, edgeWeight]

private theorem size_le_candidate_counts (U : Side Vertex)
    (path : Root3 U (t8 3 4 5) (t8 0 1 2) (t8 3 6 7)) :
    size (KG3 8) U ≤ 3 + tot leftCandidates (fun x => bit (U x)) +
      (15 - tot rightCandidates (fun y => bit (¬ U y))) := by
  obtain ⟨_, _, _, _, _, _, isolated⟩ := path
  have bound : size (KG3 8) U ≤ tot roots (fun _ => 1) +
      tot leftCandidates (fun x => bit (U x)) + tot rightCandidates (fun y => bit (U y)) := by
    unfold size
    rw [vs_eq, roots, leftCandidates, rightCandidates,
      tot_filter_mask, tot_filter_mask, tot_filter_mask, ← tadd, ← tadd]
    apply tle
    intro x
    by_cases hx : U x
    · by_cases hr : isRoot x = true
      · have hb := b01 (U x)
        by_cases hl : withoutThree x = true <;> by_cases hh : withThree x = true <;>
          simp [hx, hr, hl, hh]
      · have ne : ¬ (x = t8 3 4 5 ∨ x = t8 0 1 2 ∨ x = t8 3 6 7) := by
          simpa only [isRoot, decide_eq_true_eq] using hr
        have hm : meetsPath x = true := decide_eq_true_eq.mpr
          (isolated x hx (fun h => ne (Or.inl h.symm))
            (fun h => ne (Or.inr (Or.inl h.symm))) (fun h => ne (Or.inr (Or.inr h.symm))))
        cases ht : hasThree x <;> simp [hx, hr, withThree, withoutThree, hm, ht]
    · by_cases hr : isRoot x = true <;> simp [hx, hr]
  have hright : tot rightCandidates (fun y => bit (U y)) +
      tot rightCandidates (fun y => bit (¬ U y)) = 15 := by
    rw [← tadd, ← (show (rightCandidates.length : Int) = 15 by rw [right_length]; rfl), ← tone]
    apply teq
    intro y
    by_cases hy : U y <;> simp [hy]
  rw [tone, roots_length] at bound
  omega

/-- An isolated path whose leaves meet in one point forces the side to have size at most 21. -/
theorem oneOverlap (U : Side (TripleV 8)) (deg2 : MaxDegreeTwo U)
    (path : Root3 U (t8 3 4 5) (t8 0 1 2) (t8 3 6 7)) : size (KG3 8) U ≤ 21 := by
  classical
  let k := tot leftCandidates (fun x => bit (U x))
  let m := tot rightCandidates (fun y => bit (¬ U y))
  let incidence : Vertex → Vertex → Int := fun x y =>
    if U x then (if U y then 0 else edgeWeight x y) else 0
  have hk : k ≤ 12 := by
    unfold k
    rw [← (show (leftCandidates.length : Int) = 12 by rw [left_length]; rfl), ← tone]
    apply tle
    intro x
    by_cases hx : U x <;> simp [hx]
  have hsize : size (KG3 8) U ≤ 3 + k + (15 - m) :=
    size_le_candidate_counts U path
  -- Each selected left candidate must lose at least three of its five neighbors.
  have lower : 3 * k ≤ tot leftCandidates (fun x => tot rightCandidates (incidence x)) := by
    unfold k
    rw [← tscale]
    apply tleM
    intro x hx
    by_cases hu : U x
    · have hfive : tot rightCandidates (edgeWeight x) = 5 :=
        decide_eq_true_eq.mp (List.all_eq_true.mp leftDegrees x hx)
      have hcap := selectedDegree U deg2 x hu
      have hsplit : tot rightCandidates (edgeWeight x) =
          tot rightCandidates (fun y => if U y then edgeWeight x y else 0) +
            tot rightCandidates (incidence x) := by
        rw [← tadd]
        apply teq
        intro y
        by_cases hy : U y <;> simp [incidence, hu, hy]
      rw [bit_y hu]
      omega
    · simp [incidence, hu, tzero]
  -- Each omitted right candidate accounts for at most four such incidences.
  have upper : tot rightCandidates (fun y => tot leftCandidates (fun x => incidence x y)) ≤
      4 * m := by
    unfold m
    rw [← tscale]
    apply tleM
    intro y hy
    by_cases hu : U y
    · have hz : (fun x => incidence x y) = fun _ => 0 := by
        funext x
        simp [incidence, hu]
      simp [hz, hu, tzero]
    · have hfour : tot leftCandidates (fun x => edgeWeight x y) ≤ 4 :=
        decide_eq_true_eq.mp (List.all_eq_true.mp rightDegrees y hy)
      rw [bit_y hu]
      apply Int.le_trans _ (show tot leftCandidates (fun x => edgeWeight x y) ≤ 4 * 1 by
        simpa using hfour)
      apply tle
      intro x
      by_cases hx : U x <;> by_cases he : disj3 x y = true <;>
        simp [incidence, hu, hx, edgeWeight, he]
  rw [Kneser3.swap leftCandidates rightCandidates incidence] at lower
  omega

#print axioms oneOverlap

end Kneser3.KG83
