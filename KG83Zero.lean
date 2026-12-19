import KG83Descent

namespace Kneser3.KG83

/-- A nonempty connected set of zero vertices is contained in the complement of
a nonempty legal firing shore. Connectivity is the cut condition in `Egg`. -/
theorem exists_legal_firing_disjoint_zero_egg
    (D : Divisor (TripleV 8)) (C : Side (TripleV 8))
    (hD : Effective D) (hR : RankOne (KG3 8) D)
    (hC : Egg (KG3 8) C) (hzero : ∀ x, C x → D x = 0) :
    ∃ F : Side (TripleV 8), (∃ x, F x) ∧ inside C (outside F) ∧
      Effective (fire (KG3 8) D (ones F)) := by
  let G := KG3 8
  obtain ⟨q, hq⟩ := hC.1
  obtain ⟨f, hf, hgain⟩ := hR q
  obtain ⟨a, _, hmax⟩ := finiteMax G (fun _ => True) f ⟨q, trivial⟩
  let F : Side (TripleV 8) := fun x => f x = f a

  have row_nonneg (x : TripleV 8) (hx : F x) (y : TripleV 8) :
      0 ≤ adj G x y * (f x - f y) := by
    change f x = f a at hx
    have hy := hmax y trivial
    exact Int.mul_nonneg (adj_nn G x y) (by omega)

  have hqout : ¬ F q := by
    intro hqmax
    have hrow : 0 ≤ lap G f q := tpos (row_nonneg q hqmax)
    have hqzero := hzero q hq
    change 0 < D q - lap G f q at hgain
    omega

  have hdisjoint : inside C (outside F) := by
    intro x hx hxmax
    obtain ⟨u, v, hu, _, humax, hvout, huv⟩ :=
      hC.2 F ⟨x, hx, hxmax⟩ ⟨q, hq, hqout⟩
    have hpos : 0 < lap G f u := by
      change 0 < tot G.vs (fun y => adj G u y * (f u - f y))
      rw [← tzero G.vs]
      apply tlt (fun y _ => row_nonneg u humax y)
      refine ⟨v, G.full v, ?_⟩
      change f u = f a at humax
      change f v ≠ f a at hvout
      have hvle := hmax v trivial
      have hadj : adj G u v = 1 := by simp [adj, G, huv]
      rw [hadj, Int.one_mul]
      omega
    have huzero := hzero u hu
    have hueff := hf u
    change 0 ≤ D u - lap G f u at hueff
    omega

  refine ⟨F, ⟨a, rfl⟩, hdisjoint, ?_⟩
  -- The top level is exactly the script truncated above its maximum minus one.
  have htrim : ones F = trim f (f a - 1) := by
    funext x
    have hxle := hmax x trivial
    by_cases hx : F x
    · have hxeq : f x = f a := hx
      simp only [ones, bit_y hx, trim, hxeq]
      omega
    · have hne : f x ≠ f a := hx
      simp only [ones, bit_n hx, trim]
      omega
  rw [htrim]
  exact trim_eff G hD hf (f a - 1)

end Kneser3.KG83
