import KG83RootAction
import KG83Transitive

namespace Kneser3.KG83

open Katona

-- The transitivity module keeps its coordinate matching helpers private.
private def pathSwapLabels (a b i : Fin 8) : Fin 8 :=
  if i = a then b else if i = b then a else i

private theorem pathSwapLabels_involutive (a b i : Fin 8) :
    pathSwapLabels a b (pathSwapLabels a b i) = i := by
  by_cases hab : a = b
  · subst b
    by_cases hi : i = a
    · subst i
      simp [pathSwapLabels]
    · simp [pathSwapLabels, hi]
  · by_cases ha : i = a
    · subst i
      simp [pathSwapLabels, Ne.symm hab]
    · by_cases hb : i = b
      · subst i
        simp [pathSwapLabels, ha]
      · simp [pathSwapLabels, ha, hb]

private def pathSwap (a b : Fin 8) : Orbit.Relabeling where
  forward := pathSwapLabels a b
  backward := pathSwapLabels a b
  backward_forward := pathSwapLabels_involutive a b
  forward_backward := pathSwapLabels_involutive a b

/-- Extend a match of distinct label lists by fixing the matched tail
and sending the image of the source head to the target head. -/
private theorem matchPathLabels (xs ys : List (Fin 8)) (hx : xs.Nodup) (hy : ys.Nodup)
    (hlen : xs.length = ys.length) :
    ∃ p : Orbit.Relabeling, xs.map p.forward = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact ⟨Orbit.Relabeling.identity, rfl⟩
    | cons b vs => simp at hlen
  | cons a us ih =>
    cases ys with
    | nil => simp at hlen
    | cons b vs =>
      have ⟨ha, hus⟩ := List.pairwise_cons.mp hx
      have ⟨hb, hvs⟩ := List.pairwise_cons.mp hy
      obtain ⟨p, hp⟩ := ih vs hus hvs (Nat.succ.inj hlen)
      let q := pathSwap (p.forward a) b
      have hhead : q.forward (p.forward a) = b := by
        simp [q, pathSwap, pathSwapLabels]
      have htail : us.map (fun i => q.forward (p.forward i)) = vs := by
        calc
          _ = us.map p.forward := by
            apply List.map_congr_left
            intro i hi
            have hia : p.forward i ≠ p.forward a := by
              intro he
              exact ha i hi (by
                simpa only [p.backward_forward] using congrArg p.backward he.symm)
            have hib : p.forward i ≠ b := by
              intro he
              apply hb b
              · rw [← hp]
                exact List.mem_map.mpr ⟨i, hi, he⟩
              · rfl
            simp [q, pathSwap, pathSwapLabels, hia, hib]
          _ = vs := hp
      refine ⟨q.compose p, ?_⟩
      change q.forward (p.forward a) :: us.map (fun i => q.forward (p.forward i)) = b :: vs
      rw [hhead, htail]

private def pathTripleLabels (t : TripleV 8) : List (Fin 8) :=
  [t.val.1, t.val.2.1, t.val.2.2]

private theorem pathTripleLabels_nodup (t : TripleV 8) : (pathTripleLabels t).Nodup := by
  obtain ⟨hab, hac, hbc⟩ := triple_ne t
  simp [pathTripleLabels, List.Nodup, List.pairwise_cons, hab, hac, hbc]

private theorem pathPairLabels_nodup (x y : TripleV 8) (h : disj3 x y = true) :
    (pathTripleLabels x ++ pathTripleLabels y).Nodup := by
  rw [List.Nodup, List.pairwise_append]
  refine ⟨pathTripleLabels_nodup x, pathTripleLabels_nodup y, ?_⟩
  intro i hi j hj hij
  subst j
  have hy : has1 y i := by
    simpa [pathTripleLabels, has1] using hj
  have hx : has1 x i := by
    simpa [pathTripleLabels, has1] using hi
  have hd := (edge3_iff x y).mp h
  rcases hx with rfl | rfl | rfl
  · exact hd.1 hy
  · exact hd.2.1 hy
  · exact hd.2.2 hy

private theorem relabelPathTriple_of_coordinates (p : Orbit.Relabeling) (x y : TripleV 8)
    (ha : p.forward x.val.1 = y.val.1) (hb : p.forward x.val.2.1 = y.val.2.1)
    (hc : p.forward x.val.2.2 = y.val.2.2) : relabelTriple p x = y := by
  apply (through3_eq y (relabelTriple p x)).mp
  exact ⟨ha ▸ (has1_relabelTriple p x _).mpr (Or.inl rfl),
    hb ▸ (has1_relabelTriple p x _).mpr (Or.inr (Or.inl rfl)),
    hc ▸ (has1_relabelTriple p x _).mpr (Or.inr (Or.inr rfl))⟩

/-- Transport a disjoint pair without sorting its two vertices. -/
private theorem orderedPathPairTransport (a b : TripleV 8) (hab : disj3 a b = true) :
    ∃ p : Orbit.Relabeling,
      relabelTriple p a = t8 3 4 5 ∧ relabelTriple p b = t8 0 1 2 := by
  obtain ⟨p, hp⟩ := matchPathLabels (pathTripleLabels a ++ pathTripleLabels b)
    (pathTripleLabels (t8 3 4 5) ++ pathTripleLabels (t8 0 1 2))
    (pathPairLabels_nodup a b hab) (pathPairLabels_nodup _ _ (by decide)) rfl
  simp only [pathTripleLabels, List.cons_append, List.nil_append, List.map_cons,
    List.map_nil, List.cons.injEq, eq_self, and_true] at hp
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hp
  exact ⟨p, relabelPathTriple_of_coordinates p a _ h₁ h₂ h₃,
    relabelPathTriple_of_coordinates p b _ h₄ h₅ h₆⟩

private theorem pathEndpointChoices :
    ∀ c ∈ T8, disj3 (t8 0 1 2) c = true → c ≠ t8 3 4 5 →
      c = t8 3 4 6 ∨
      c = t8 3 4 7 ∨
      c = t8 3 5 6 ∨
      c = t8 3 5 7 ∨
      c = t8 3 6 7 ∨
      c = t8 4 5 6 ∨
      c = t8 4 5 7 ∨
      c = t8 4 6 7 ∨
      c = t8 5 6 7 := by
  decide +kernel

/-- After fixing the first edge, the nine remaining endpoints reduce to two
representatives under permutations of {3, 4, 5} and {6, 7}. -/
private theorem stabilizePathEndpoint (c : TripleV 8)
    (hbc : disj3 (t8 0 1 2) c = true) (hac : c ≠ t8 3 4 5) :
    ∃ q : Orbit.Relabeling,
      relabelTriple q (t8 3 4 5) = t8 3 4 5 ∧
      relabelTriple q (t8 0 1 2) = t8 0 1 2 ∧
      (relabelTriple q c = t8 3 6 7 ∨ relabelTriple q c = t8 3 4 6) := by
  rcases pathEndpointChoices c (T8_full c) hbc hac with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨Orbit.Relabeling.identity, by decide, by decide, Or.inr (by decide)⟩
  · exact ⟨pathSwap 6 7, by decide, by decide, Or.inr (by decide)⟩
  · exact ⟨pathSwap 4 5, by decide, by decide, Or.inr (by decide)⟩
  · exact ⟨(pathSwap 6 7).compose (pathSwap 4 5), by decide, by decide, Or.inr (by decide)⟩
  · exact ⟨Orbit.Relabeling.identity, by decide, by decide, Or.inl (by decide)⟩
  · exact ⟨pathSwap 3 5, by decide, by decide, Or.inr (by decide)⟩
  · exact ⟨(pathSwap 6 7).compose (pathSwap 3 5), by decide, by decide, Or.inr (by decide)⟩
  · exact ⟨pathSwap 3 4, by decide, by decide, Or.inl (by decide)⟩
  · exact ⟨pathSwap 3 5, by decide, by decide, Or.inl (by decide)⟩

/-- Normalize an ordered isolated three-vertex path by a single ground relabeling. -/
theorem root3_canonicalPath {U : Side (TripleV 8)} {a b c : TripleV 8}
    (h : Root3 U a b c) :
    ∃ p : Orbit.Relabeling,
      relabelTriple p a = t8 3 4 5 ∧ relabelTriple p b = t8 0 1 2 ∧
      (relabelTriple p c = t8 3 6 7 ∨ relabelTriple p c = t8 3 4 6) := by
  obtain ⟨_, hac, _, hab, hbc, _, _⟩ := h
  obtain ⟨p, ha, hb⟩ := orderedPathPairTransport a b hab.2.2
  have hedge : disj3 (t8 0 1 2) (relabelTriple p c) = true := by
    rw [← hb, disj3_relabelTriple]
    exact hbc.2.2
  have hne : relabelTriple p c ≠ t8 3 4 5 := by
    intro he
    apply hac
    have he' := congrArg (relabelTriple p.inverse) (ha.trans he.symm)
    simpa only [relabelTriple_inverse] using he'
  obtain ⟨q, hqa, hqb, hqc⟩ := stabilizePathEndpoint (relabelTriple p c) hedge hne
  refine ⟨q.compose p, ?_, ?_, ?_⟩
  · rw [relabelTriple_compose, ha, hqa]
  · rw [relabelTriple_compose, hb, hqb]
  · rw [relabelTriple_compose]
    exact hqc

#print axioms root3_canonicalPath

end Kneser3.KG83
