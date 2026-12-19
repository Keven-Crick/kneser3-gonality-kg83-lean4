import KG83

namespace Kneser3.KG83

-- Every pair is adjacent or has a common neighbor among the 56 triples.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem adjacentOrCommonIdx :
    ∀ i j : Fin 56, adjIdx i j = true ∨
      (List.finRange 56).any (fun k => adjIdx i k && adjIdx k j) = true := by
  decide +kernel

private theorem adjacentOrCommon (x y : TripleV 8) :
    (KG3 8).edge x y = true ∨
      ∃ z, (KG3 8).edge x z = true ∧ (KG3 8).edge z y = true := by
  rcases adjacentOrCommonIdx (idx x) (idx y) with h | h
  · exact Or.inl ((edge_idx x y).trans h)
  · obtain ⟨k, _, hk⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true] at hk
    obtain ⟨hx, hy⟩ := hk
    refine Or.inr ⟨tri k, ?_, ?_⟩
    · simpa only [edge_idx, idx_tri] using
        (show adjIdx (idx x) k = true from hx)
    · simpa only [edge_idx, idx_tri] using
        (show adjIdx k (idx y) = true from hy)

private theorem adjacentFiringGap (D f : Divisor (TripleV 8))
    (hd : Effective D) (he : Effective (fire (KG3 8) D f))
    (x y : TripleV 8) (hxy : (KG3 8).edge x y = true) :
    f x - f y ≤ deg (KG3 8) D := by
  let G := KG3 8
  by_cases hlt : f y < f x
  · let A := high f (f y)
    let flow := fun a b => bit (A a) * adj G a b * bit (¬ A b) * (f a - f b)
    have hnonneg (a b : TripleV 8) : 0 ≤ flow a b := by
      by_cases ha : A a
      · by_cases hb : A b
        · simp [flow, hb]
        · have ha' : f y < f a := ha
          have hb' : ¬ f y < f b := hb
          rcases adj01 G a b with h | h <;> simp [flow, ha, hb, h] <;> omega
      · simp [flow, ha]
    have hterm : flow x y = f x - f y := by
      have hx : A x := hlt
      have hy : ¬ A y := Int.lt_irrefl _
      have hAdj : adj G x y = 1 := by
        change (if (KG3 8).edge x y then (1 : Int) else 0) = 1
        simp [hxy]
      simp only [flow, bit_y hx, bit_y hy, hAdj, Int.one_mul, Int.mul_one]
    have hflux : tot G.vs (fun a => bit (A a) * lap G f a) =
        tot G.vs (fun a => tot G.vs (flow a)) := flux G f A
    calc
      f x - f y = flow x y := hterm.symm
      _ ≤ tot G.vs (flow x) := by
        rw [← delta y (flow x) G.nodup (G.full y)]
        apply tle
        intro b
        rcases b01 (b = y) with h | h <;> simp only [h, Int.zero_mul, Int.one_mul]
        · exact hnonneg x b
        · exact Int.le_refl _
      _ ≤ tot G.vs (fun a => tot G.vs (flow a)) := by
        rw [← delta x (fun a => tot G.vs (flow a)) G.nodup (G.full x)]
        apply tle
        intro a
        rcases b01 (a = x) with h | h <;> simp only [h, Int.zero_mul, Int.one_mul]
        · exact tpos (hnonneg a)
        · exact Int.le_refl _
      _ = tot G.vs (fun a => bit (A a) * lap G f a) := hflux.symm
      _ ≤ deg G D := by
        change tot G.vs (fun a => bit (A a) * lap G f a) ≤ tot G.vs D
        apply tle
        intro a
        have hpost : 0 ≤ D a - lap G f a := he a
        rcases b01 (A a) with h | h <;> simp only [h, Int.zero_mul, Int.one_mul]
        · exact hd a
        · omega
  · have hdeg : 0 ≤ deg G D := tpos hd
    change f x - f y ≤ deg G D
    omega

/-- Two effective endpoints of a firing bound its potential difference by twice their degree. -/
theorem firingGap (D f : Divisor (TripleV 8))
    (hd : Effective D) (he : Effective (fire (KG3 8) D f))
    (x y : TripleV 8) : f x - f y ≤ 2 * deg (KG3 8) D := by
  rcases adjacentOrCommon x y with hxy | ⟨z, hxz, hzy⟩
  · have h := adjacentFiringGap D f hd he x y hxy
    have hdeg : 0 ≤ deg (KG3 8) D := tpos hd
    omega
  · have h₁ := adjacentFiringGap D f hd he x z hxz
    have h₂ := adjacentFiringGap D f hd he z y hzy
    omega

end Kneser3.KG83
