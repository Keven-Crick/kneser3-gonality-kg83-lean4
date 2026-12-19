import KG83CanonicalPath

namespace Kneser3.KG83

open Katona

private def cycleSwapLabel (a b i : Fin 8) : Fin 8 :=
  if i = a then b else if i = b then a else i

private theorem cycleSwapLabel_involutive (a b i : Fin 8) :
    cycleSwapLabel a b (cycleSwapLabel a b i) = i := by
  by_cases hab : a = b
  · subst b
    by_cases hi : i = a
    · subst i
      simp [cycleSwapLabel]
    · simp [cycleSwapLabel, hi]
  · by_cases ha : i = a
    · subst i
      simp [cycleSwapLabel, Ne.symm hab]
    · by_cases hb : i = b
      · subst i
        simp [cycleSwapLabel, ha]
      · simp [cycleSwapLabel, ha, hb]

private def cycleSwap (a b : Fin 8) : Orbit.Relabeling where
  forward := cycleSwapLabel a b
  backward := cycleSwapLabel a b
  backward_forward := cycleSwapLabel_involutive a b
  forward_backward := cycleSwapLabel_involutive a b

private theorem commonNeighbor367 :
    ∀ x ∈ T8, disj3 (t8 3 4 5) x = true → disj3 (t8 3 6 7) x = true →
      x = t8 0 1 2 := by
  decide +kernel

private theorem otherCommonNeighbors346 :
    ∀ x ∈ T8, disj3 (t8 3 4 5) x = true → disj3 (t8 3 4 6) x = true →
      x ≠ t8 0 1 2 → x = t8 0 1 7 ∨ x = t8 0 2 7 ∨ x = t8 1 2 7 := by
  decide +kernel

private theorem stabilizeCycleEndpoint (x : TripleV 8)
    (ha : disj3 (t8 3 4 5) x = true) (hc : disj3 (t8 3 4 6) x = true)
    (hb : x ≠ t8 0 1 2) :
    ∃ q : Orbit.Relabeling,
      relabelTriple q (t8 3 4 5) = t8 3 4 5 ∧
      relabelTriple q (t8 0 1 2) = t8 0 1 2 ∧
      relabelTriple q (t8 3 4 6) = t8 3 4 6 ∧
      relabelTriple q x = t8 0 1 7 := by
  rcases otherCommonNeighbors346 x (T8_full x) ha hc hb with rfl | rfl | rfl
  · exact ⟨Orbit.Relabeling.identity, by decide, by decide, by decide, by decide⟩
  · exact ⟨cycleSwap 1 2, by decide, by decide, by decide, by decide⟩
  · exact ⟨cycleSwap 0 2, by decide, by decide, by decide, by decide⟩

/-- Normalize the four vertices of an ordered isolated cycle by one relabeling. -/
theorem root4_canonicalCycle {U : Side (TripleV 8)} {a b c d : TripleV 8}
    (h : Root4 U a b c d) :
    ∃ p : Orbit.Relabeling,
      relabelTriple p a = t8 3 4 5 ∧ relabelTriple p b = t8 0 1 2 ∧
      relabelTriple p c = t8 3 4 6 ∧ relabelTriple p d = t8 0 1 7 := by
  obtain ⟨nab, nac, nad, nbc, nbd, ncd, hab, hbc, had, hcd, eac, _, hout⟩ := h
  let V : Side (TripleV 8) := fun x => U x ∧ x ≠ d
  have hpath : Root3 V a b c := by
    refine ⟨nab, nac, nbc, ⟨⟨hab.1, nad⟩, ⟨hab.2.1, nbd⟩, hab.2.2⟩,
      ⟨⟨hbc.1, nbd⟩, ⟨hbc.2.1, ncd⟩, hbc.2.2⟩, eac, ?_⟩
    intro x hx hax hbx hcx
    have he := hout x hx.1 hax hbx hcx (Ne.symm hx.2)
    exact ⟨he.1, he.2.1, he.2.2.1⟩
  obtain ⟨p, ha, hb, hc⟩ := root3_canonicalPath hpath
  have had' : disj3 (t8 3 4 5) (relabelTriple p d) = true := by
    rw [← ha, disj3_relabelTriple]
    exact had.2.2
  have hcd' : disj3 (relabelTriple p c) (relabelTriple p d) = true := by
    rw [disj3_relabelTriple]
    exact hcd.2.2
  have hdb : relabelTriple p d ≠ t8 0 1 2 := by
    intro hd
    apply nbd
    have he := congrArg (relabelTriple p.inverse) (hb.trans hd.symm)
    simpa only [relabelTriple_inverse] using he
  have hc' : relabelTriple p c = t8 3 4 6 := by
    rcases hc with h367 | h346
    · rw [h367] at hcd'
      exact (hdb (commonNeighbor367 _ (T8_full _) had' hcd')).elim
    · exact h346
  rw [hc'] at hcd'
  obtain ⟨q, hqa, hqb, hqc, hqd⟩ :=
    stabilizeCycleEndpoint (relabelTriple p d) had' hcd' hdb
  refine ⟨q.compose p, ?_, ?_, ?_, ?_⟩
  · rw [relabelTriple_compose, ha, hqa]
  · rw [relabelTriple_compose, hb, hqb]
  · rw [relabelTriple_compose, hc', hqc]
  · rw [relabelTriple_compose]
    exact hqd

#print axioms root4_canonicalCycle

end Kneser3.KG83
