import KG83PairAction

namespace Kneser3.KG83.Katona

private def swapLabels (a b i : Fin 8) : Fin 8 :=
  if i = a then b else if i = b then a else i

private theorem swapLabels_involutive (a b i : Fin 8) :
    swapLabels a b (swapLabels a b i) = i := by
  by_cases hab : a = b
  · subst b
    by_cases hi : i = a
    · subst i
      simp [swapLabels]
    · simp [swapLabels, hi]
  · by_cases ha : i = a
    · subst i
      simp [swapLabels, Ne.symm hab]
    · by_cases hb : i = b
      · subst i
        simp [swapLabels, ha]
      · simp [swapLabels, ha, hb]

private def swapRelabeling (a b : Fin 8) : Orbit.Relabeling where
  forward := swapLabels a b
  backward := swapLabels a b
  backward_forward := swapLabels_involutive a b
  forward_backward := swapLabels_involutive a b

/-- Extend a match of distinct label lists by fixing the matched tail
and sending the image of the source head to the target head. -/
private theorem matchLabels (xs ys : List (Fin 8)) (hx : xs.Nodup) (hy : ys.Nodup)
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
      let q := swapRelabeling (p.forward a) b
      have hhead : q.forward (p.forward a) = b := by
        simp [q, swapRelabeling, swapLabels]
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
            simp [q, swapRelabeling, swapLabels, hia, hib]
          _ = vs := hp
      refine ⟨q.compose p, ?_⟩
      change q.forward (p.forward a) :: us.map (fun i => q.forward (p.forward i)) = b :: vs
      rw [hhead, htail]

private def tripleLabels (t : TripleV 8) : List (Fin 8) :=
  [t.val.1, t.val.2.1, t.val.2.2]

private theorem tripleLabels_nodup (t : TripleV 8) : (tripleLabels t).Nodup := by
  obtain ⟨hab, hac, hbc⟩ := triple_ne t
  simp [tripleLabels, List.Nodup, List.pairwise_cons, hab, hac, hbc]

private theorem pairLabels_nodup (x y : TripleV 8) (h : disj3 x y = true) :
    (tripleLabels x ++ tripleLabels y).Nodup := by
  rw [List.Nodup, List.pairwise_append]
  refine ⟨tripleLabels_nodup x, tripleLabels_nodup y, ?_⟩
  intro i hi j hj hij
  subst j
  have hy : has1 y i := by
    simpa [tripleLabels, has1] using hj
  have hx : has1 x i := by
    simpa [tripleLabels, has1] using hi
  have hd := (edge3_iff x y).mp h
  rcases hx with rfl | rfl | rfl
  · exact hd.1 hy
  · exact hd.2.1 hy
  · exact hd.2.2 hy

private theorem relabelTriple_of_coordinates (p : Orbit.Relabeling) (x y : TripleV 8)
    (ha : p.forward x.val.1 = y.val.1) (hb : p.forward x.val.2.1 = y.val.2.1)
    (hc : p.forward x.val.2.2 = y.val.2.2) : relabelTriple p x = y := by
  apply (through3_eq y (relabelTriple p x)).mp
  exact ⟨ha ▸ (has1_relabelTriple p x _).mpr (Or.inl rfl),
    hb ▸ (has1_relabelTriple p x _).mpr (Or.inr (Or.inl rfl)),
    hc ▸ (has1_relabelTriple p x _).mpr (Or.inr (Or.inr rfl))⟩

/-- Any triple can be carried to any other triple by a ground relabeling. -/
theorem tripleTransitive (x y : TripleV 8) : ∃ p : Orbit.Relabeling, relabelTriple p x = y := by
  obtain ⟨p, hp⟩ := matchLabels (tripleLabels x) (tripleLabels y)
    (tripleLabels_nodup x) (tripleLabels_nodup y) rfl
  simp only [tripleLabels, List.map_cons, List.map_nil, List.cons.injEq, eq_self, and_true] at hp
  exact ⟨p, relabelTriple_of_coordinates p x y hp.1 hp.2.1 hp.2.2⟩

/-- Any canonically ordered disjoint pair can be carried to any other. -/
theorem pairTransitive (x y : TripleV 8 × TripleV 8) (hx : x ∈ pairs8) (hy : y ∈ pairs8) :
    ∃ p : Orbit.Relabeling, relabelPair p x = y := by
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := y
  have ⟨hcd, hyDisj⟩ := mem_pairs8.mp hy
  obtain ⟨p, hp⟩ := matchLabels (tripleLabels a ++ tripleLabels b)
    (tripleLabels c ++ tripleLabels d) (pairLabels_nodup a b (mem_pairs8.mp hx).2)
    (pairLabels_nodup c d hyDisj) rfl
  simp only [tripleLabels, List.cons_append, List.nil_append, List.map_cons,
    List.map_nil, List.cons.injEq, eq_self, and_true] at hp
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hp
  have hac := relabelTriple_of_coordinates p a c h₁ h₂ h₃
  have hbd := relabelTriple_of_coordinates p b d h₄ h₅ h₆
  refine ⟨p, ?_⟩
  unfold relabelPair
  change (if tripleKey (relabelTriple p a) < tripleKey (relabelTriple p b)
    then (relabelTriple p a, relabelTriple p b)
    else (relabelTriple p b, relabelTriple p a)) = (c, d)
  rw [hac, hbd, if_pos hcd]

#print axioms tripleTransitive
#print axioms pairTransitive

end Kneser3.KG83.Katona
