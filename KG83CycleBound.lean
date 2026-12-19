import KG83Prune
import KG83CanonicalCycle
import KG83Forcing

namespace Kneser3.KG83

private def cycleRoots : List (TripleV 8) :=
  [t8 3 4 5, t8 0 1 2, t8 3 4 6, t8 0 1 7]

private def cycleCandidates : List (TripleV 8) :=
  T8.filter fun x => decide (
    disj3 (t8 3 4 5) x = false ∧ disj3 (t8 0 1 2) x = false ∧
    disj3 (t8 3 4 6) x = false ∧ disj3 (t8 0 1 7) x = false)

private theorem cycleCandidates_length : cycleCandidates.length = 24 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cyclePrune : pruneMaxDegreeTwo cycleCandidates 19 = true := by
  decide +kernel

private theorem cycleRoots_size : size (KG3 8) (fun x => x ∈ cycleRoots) = 4 := by
  rw [size_dec (fun x => x ∈ cycleRoots)]
  decide +kernel

private theorem size_le_offCycle_add_four (U : Side (TripleV 8)) :
    size (KG3 8) U ≤ size (KG3 8) (fun x => U x ∧ x ∉ cycleRoots) + 4 := by
  calc
    size (KG3 8) U ≤
        size (KG3 8) (fun x => U x ∧ x ∉ cycleRoots) +
          size (KG3 8) (fun x => x ∈ cycleRoots) := by
      unfold size
      rw [← tadd]
      apply tle
      intro x
      by_cases hr : x ∈ cycleRoots <;> by_cases hu : U x <;> simp [hr, hu]
    _ = _ := by rw [cycleRoots_size]

/-- A side with an isolated four-cycle and no four-vertex tree has size at most 22. -/
theorem excludeCycle : ExcludeC4 := by
  intro U a b c d hfree hcycle
  obtain ⟨p, ha, hb, hc, hd⟩ := root4_canonicalCycle hcycle
  let V := moveSide p U
  have hroot : Root4 V (t8 3 4 5) (t8 0 1 2) (t8 3 4 6) (t8 0 1 7) := by
    simpa only [ha, hb, hc, hd] using (root4_moveSide_iff p U a b c d).mpr hcycle
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hisolated⟩ := hroot
  have hdegree : MaxDegreeTwo V :=
    (maxDegreeTwo_moveSide_iff p U).mpr (maxDegreeTwo_of_treeFour_free hfree)
  let W : Side (TripleV 8) := fun x => V x ∧ x ∉ cycleRoots
  have hdegreeW : MaxDegreeTwo W := by
    intro x y z w hxy hxz hxw hyz hyw hzw
    exact hdegree ⟨hxy.1.1, hxy.2.1.1, hxy.2.2⟩
      ⟨hxz.1.1, hxz.2.1.1, hxz.2.2⟩ ⟨hxw.1.1, hxw.2.1.1, hxw.2.2⟩
      hyz hyw hzw
  have hsubset : ∀ x, W x → x ∈ cycleCandidates := by
    intro x hx
    have hne : ∀ r ∈ cycleRoots, r ≠ x :=
      fun r hr e => hx.2 (e ▸ hr)
    have he := hisolated x hx.1 (hne _ (by simp [cycleRoots]))
      (hne _ (by simp [cycleRoots])) (hne _ (by simp [cycleRoots]))
      (hne _ (by simp [cycleRoots]))
    exact List.mem_filter.mpr ⟨T8_full x, decide_eq_true_eq.mpr he⟩
  have hsmall : size (KG3 8) W ≤ 18 := by
    have h := pruneMaxDegreeTwo_sound cyclePrune hdegreeW hsubset
    omega
  have hsize : size (KG3 8) V ≤ size (KG3 8) W + 4 :=
    size_le_offCycle_add_four V
  have hmove : size (KG3 8) V = size (KG3 8) U := size_moveSide p U
  omega

#print axioms excludeCycle

end Kneser3.KG83
