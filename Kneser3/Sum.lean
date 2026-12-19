import Kneser3.Basic

namespace Kneser3

set_option maxHeartbeats 1000000

variable {V W : Type}

@[simp] theorem bit_y {p : Prop} (h : p) : bit p = 1 := by simp [bit, h]
@[simp] theorem bit_n {p : Prop} (h : ¬p) : bit p = 0 := by simp [bit, h]
theorem b01 (p : Prop) : bit p = 0 ∨ bit p = 1 := by by_cases h : p <;> simp [h]
theorem bit_neg (p : Prop) : bit (¬p) = 1 - bit p := by by_cases h : p <;> simp [h]
theorem bit_and (p q : Prop) : bit (p ∧ q) = bit p * bit q := by by_cases h : p <;> simp [h]
theorem bit_or (p q : Prop) : bit (p ∨ q) = bit p + bit q - bit (p ∧ q) := by
  by_cases h : p <;> by_cases g : q <;> simp [h, g]

theorem bit_iff {p q : Prop} (h : p ↔ q) : bit p = bit q := by
  by_cases hp : p
  · simp [hp, h.mp hp]
  · have hq : ¬q := fun hq => hp (h.mpr hq)
    simp [hp, hq]

variable {L : List V} {f g : V → Int}

theorem teq (h : ∀ x, f x = g x) : tot L f = tot L g := by rw [funext h]
theorem tcons (x : V) : tot (x :: L) f = f x + tot L f := by simp [tot]

theorem tadd (L : List V) (f g : V → Int) :
    tot L (fun x => f x + g x) = tot L f + tot L g := by
  induction L with
  | nil => simp [tot]
  | cons x l ih => simp only [tcons, ih]; omega

theorem tsub (L : List V) (f g : V → Int) :
    tot L (fun x => f x - g x) = tot L f - tot L g := by
  induction L with
  | nil => simp [tot]
  | cons x l ih => simp only [tcons, ih]; omega

theorem tscale (L : List V) (a : Int) (f : V → Int) :
    tot L (fun x => a * f x) = a * tot L f := by
  induction L with
  | nil => simp [tot]
  | cons x l ih => simp only [tcons, ih, Int.mul_add]

theorem tright (L : List V) (f : V → Int) (a : Int) :
    tot L (fun x => f x * a) = tot L f * a := by
  induction L with
  | nil => simp [tot]
  | cons x l ih => simp only [tcons, ih, Int.add_mul]

theorem tconst (L : List V) (a : Int) : tot L (fun _ => a) = L.length * a := by
  induction L with
  | nil => simp [tot]
  | cons x l ih => simp [tcons, ih, Int.add_mul, Int.add_comm]

theorem tzero (L : List V) : tot L (fun _ => 0) = 0 := by simp [tconst]
theorem tone (L : List V) : tot L (fun _ => 1) = L.length := by simp [tconst]

theorem swap (L : List V) (M : List W) (f : V → W → Int) :
    tot L (fun x => tot M (fun y => f x y)) = tot M (fun y => tot L (fun x => f x y)) := by
  induction L with
  | nil =>
    have zz (h : V → Int) : tot [] h = 0 := rfl
    simp only [zz, tzero]
  | cons x l ih => simp only [tcons, ih, tadd]

theorem tleM (h : ∀ x ∈ L, f x ≤ g x) : tot L f ≤ tot L g := by
  induction L with
  | nil => exact Int.le_refl 0
  | cons a l ih =>
    rw [tcons, tcons]
    exact Int.add_le_add (h _ (by simp)) (ih fun x hx => h _ (by simp [hx]))

theorem tle (h : ∀ x, f x ≤ g x) : tot L f ≤ tot L g := tleM fun x _ => h x

theorem tpos (h : ∀ x, 0 ≤ f x) : 0 ≤ tot L f := by
  rw [← tzero L]
  exact tle h

theorem tlt (h : ∀ x ∈ L, f x ≤ g x) (k : ∃ x ∈ L, f x < g x) : tot L f < tot L g := by
  induction L with
  | nil => simp at k
  | cons a l ih =>
    rw [tcons, tcons]
    have h1 := h a (by simp)
    have h2 : ∀ x ∈ l, f x ≤ g x := fun x hx => h x (by simp [hx])
    obtain ⟨x, hx, hg⟩ := k
    rcases List.mem_cons.mp hx with rfl | hx
    · have := tleM h2; omega
    · have := ih h2 ⟨x, hx, hg⟩; omega

theorem delta (u : V) (f : V → Int) (hn : L.Nodup) (hu : u ∈ L) :
    tot L (fun x => bit (x = u) * f x) = f u := by
  induction L with
  | nil => simp at hu
  | cons x l ih =>
    rw [tcons]
    obtain ⟨h1, h2⟩ := List.nodup_cons.mp hn
    rcases List.mem_cons.mp hu with rfl | hu
    · have e : tot l (fun y => bit (y = u) * f y) = 0 := by
        rw [← tzero l]
        unfold tot
        congr 1
        apply List.map_congr_left
        intro y hy
        have n : y ≠ u := by intro he; subst y; contradiction
        simp [n]
      simp [e]
    · have n : x ≠ u := by intro he; subst x; contradiction
      simp [ih h2 hu, n]

theorem single (u : V) (hn : L.Nodup) (hu : u ∈ L) : tot L (fun x => bit (x = u)) = 1 := by
  simpa using delta u (fun _ => 1) hn hu

theorem sq_nonneg_int (z : Int) : 0 ≤ z * z := by
  by_cases h : 0 ≤ z
  · exact Int.mul_nonneg h h
  · have h2 : 0 ≤ -z := by omega
    have h3 := Int.mul_nonneg h2 h2
    simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg] at h3
    exact h3

theorem mul_le_mul_nonneg_left {c a b : Int} (hc : 0 ≤ c) (h : a ≤ b) : c * a ≤ c * b := by
  have h1 : 0 ≤ c * (b - a) := Int.mul_nonneg hc (by omega)
  rw [Int.mul_sub] at h1
  omega

theorem le_of_mul_le_mul_pos {c a b : Int} (hc : 0 < c) (h : c * a ≤ c * b) : a ≤ b := by
  apply Classical.byContradiction
  intro hlt
  have h1 : 0 < a - b := by omega
  have h2 : 0 < c * (a - b) := Int.mul_pos hc h1
  rw [Int.mul_sub] at h2
  omega

/-- Pure-integer Cauchy-Schwarz via Lagrange's identity. -/
theorem integer_cs_pair (L : List V) (a b : V → Int) :
    tot L (fun x => a x * b x) * tot L (fun x => a x * b x) ≤
    tot L (fun x => a x * a x) * tot L (fun x => b x * b x) := by
  have h0 : 0 ≤ tot L (fun x => tot L (fun y =>
      (a x * b y - a y * b x) * (a x * b y - a y * b x))) :=
    tpos fun x => tpos fun y => sq_nonneg_int _
  have hexp (x y : V) :
      (a x * b y - a y * b x) * (a x * b y - a y * b x) =
      (a x * a x) * (b y * b y) + (a y * a y) * (b x * b x) -
      2 * ((a x * b x) * (a y * b y)) := by grind
  have hrew : tot L (fun x => tot L (fun y =>
      (a x * b y - a y * b x) * (a x * b y - a y * b x))) =
      2 * (tot L (fun x => a x * a x) * tot L (fun x => b x * b x)) -
      2 * (tot L (fun x => a x * b x) * tot L (fun x => a x * b x)) := by
    have hstep : tot L (fun x => tot L (fun y =>
        (a x * b y - a y * b x) * (a x * b y - a y * b x))) =
        tot L (fun x => tot L (fun y => (a x * a x) * (b y * b y))) +
        tot L (fun x => tot L (fun y => (a y * a y) * (b x * b x))) -
        tot L (fun x => tot L (fun y => 2 * ((a x * b x) * (a y * b y)))) := by
      simp only [hexp, tsub, tadd]
    rw [hstep]
    have t1 : tot L (fun x => tot L (fun y => (a x * a x) * (b y * b y))) =
        tot L (fun x => a x * a x) * tot L (fun y => b y * b y) := by
      simp only [tscale, tright]
    have t2 : tot L (fun x => tot L (fun y => (a y * a y) * (b x * b x))) =
        tot L (fun x => a x * a x) * tot L (fun y => b y * b y) := by
      rw [swap]
      simp only [tscale, tright]
    have t3 : tot L (fun x => tot L (fun y => 2 * ((a x * b x) * (a y * b y)))) =
        2 * (tot L (fun x => a x * b x) * tot L (fun y => a y * b y)) := by
      simp only [tscale, tright]
    rw [t1, t2, t3]
    omega
  rw [hrew] at h0
  omega

/-- Pure-integer Cauchy-Schwarz against the constant vector 1. -/
theorem integer_cs (L : List V) (f : V → Int) :
    tot L f * tot L f ≤ (L.length : Int) * tot L (fun x => f x * f x) := by
  have h := integer_cs_pair L f (fun _ => 1)
  simp only [Int.mul_one, tone] at h
  rw [Int.mul_comm (tot L (fun x => f x * f x))] at h
  exact h

theorem exists_of_tot_bit_pos {L : List V} {P : V → Prop}
    (h : 1 ≤ tot L (fun x => bit (P x))) : ∃ x ∈ L, P x := by
  apply Classical.byContradiction
  intro hn
  have hz : tot L (fun x => bit (P x)) = 0 := by
    rw [← tzero L]
    unfold tot
    congr 1
    apply List.map_congr_left
    intro x hx
    have hnp : ¬ P x := fun hp => hn ⟨x, hx, hp⟩
    simp [hnp]
  omega

theorem exists_ne_of_tot_bit_ge2 {L : List V} {P : V → Prop}
    (hn : L.Nodup) (hfull : ∀ x, x ∈ L) (h : 2 ≤ tot L (fun x => bit (P x))) (d : V) :
    ∃ e : V, e ≠ d ∧ P e := by
  apply Classical.byContradiction
  intro hno
  have hle : tot L (fun x => bit (P x)) ≤ tot L (fun x => bit (x = d)) := by
    apply tle
    intro x
    by_cases hp : P x
    · have heq : x = d := Classical.byContradiction fun hne => hno ⟨x, hne, hp⟩
      rw [bit_y hp, bit_y heq]
      exact Int.le_refl 1
    · simp [hp]
      have := b01 (x = d)
      omega
  rw [single d hn (hfull d)] at hle
  omega

theorem exists_two_ne_of_tot_bit_ge3 {L : List V} {P : V → Prop}
    (hn : L.Nodup) (hfull : ∀ x, x ∈ L) (h : 3 ≤ tot L (fun x => bit (P x))) (d : V) :
    ∃ e1 e2 : V, e1 ≠ d ∧ e2 ≠ d ∧ e1 ≠ e2 ∧ P e1 ∧ P e2 := by
  have hge2 : 2 ≤ tot L (fun x => bit (P x)) := by omega
  obtain ⟨e1, hne1, hp1⟩ := exists_ne_of_tot_bit_ge2 (P := P) hn hfull hge2 d
  have h2 : ∃ e2 : V, e2 ≠ d ∧ e2 ≠ e1 ∧ P e2 := by
    apply Classical.byContradiction
    intro hno
    have hle : tot L (fun x => bit (P x)) ≤
        tot L (fun x => bit (x = d) + bit (x = e1)) := by
      apply tle
      intro x
      by_cases hp : P x
      · by_cases hd : x = d
        · have := b01 (x = e1); rw [bit_y hp, bit_y hd]; omega
        · have he1 : x = e1 := Classical.byContradiction fun hne => hno ⟨x, hd, hne, hp⟩
          simp only [bit_y hp, bit_n hd, bit_y he1]; omega
      · have := b01 (x = d); have := b01 (x = e1); simp [hp]; omega
    rw [tadd, single d hn (hfull d), single e1 hn (hfull e1)] at hle
    omega
  obtain ⟨e2, hne2, hne12, hp2⟩ := h2
  exact ⟨e1, e2, hne1, hne2, Ne.symm hne12, hp1, hp2⟩

theorem maxAux (P : V → Prop) (w : V → Int) (b : Int)
    (hb : ∀ x, P x → w x ≤ b) (k : Nat) (a : V) (ha : P a) (hk : b ≤ w a + k) :
    ∃ x, P x ∧ ∀ y, P y → w y ≤ w x := by
  induction k generalizing a with
  | zero => exact ⟨a, ha, fun y hy => by have := hb y hy; omega⟩
  | succ k ih =>
    by_cases h : ∃ y, P y ∧ w a < w y
    · obtain ⟨y, hy, he⟩ := h
      exact ih y hy (by omega)
    · exact ⟨a, ha, fun y hy => Int.le_of_not_gt fun e => h ⟨y, hy, e⟩⟩

theorem boundedMax {P : V → Prop} {w : V → Int} {b : Int}
    (ha : ∃ x, P x) (hb : ∀ x, P x → w x ≤ b) :
    ∃ x, P x ∧ ∀ y, P y → w y ≤ w x := by
  obtain ⟨x, hx⟩ := ha
  exact maxAux P w b hb (b - w x).toNat x hx (by omega)

theorem finiteMax (G : Graph V) (P : Side V) (w : V → Int) (ha : ∃ x, P x) :
    ∃ x, P x ∧ ∀ y, P y → w y ≤ w x := by
  apply boundedMax (b := tot G.vs (fun x => max (w x) 0)) ha
  intro x _
  rw [← delta x w G.nodup (G.full x)]
  apply tle
  intro y
  rcases b01 (y = x) with h | h <;> simp [h] <;> omega

/-- Exact integer divisibility for choose2. -/
theorem two_choose2 (m : Nat) : 2 * choose2 m = (m : Int) * ((m : Int) - 1) := by
  have hex : ∃ q : Int, (m : Int) * ((m : Int) - 1) = q * 2 := by
    induction m with
    | zero => exact ⟨0, by decide⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      refine ⟨q + (k : Int), ?_⟩
      have hcast : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
      rw [hcast]
      grind
  obtain ⟨q, hq⟩ := hex
  have hdiv : choose2 m = q := by
    unfold choose2
    exact Int.ediv_eq_of_eq_mul_right (by decide) (hq.trans (Int.mul_comm q 2))
  rw [hdiv, hq, Int.mul_comm]

/-- Exact integer divisibility for choose3. -/
theorem six_choose3 (m : Nat) :
    6 * choose3 m = (m : Int) * ((m : Int) - 1) * ((m : Int) - 2) := by
  have hex : ∃ q : Int, (m : Int) * ((m : Int) - 1) * ((m : Int) - 2) = q * 6 := by
    induction m with
    | zero => exact ⟨0, by decide⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      refine ⟨q + choose2 k, ?_⟩
      have h2 := two_choose2 k
      have hcast : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
      rw [hcast]
      grind
  obtain ⟨q, hq⟩ := hex
  have hdiv : choose3 m = q := by
    unfold choose3
    exact Int.ediv_eq_of_eq_mul_right (by decide) (hq.trans (Int.mul_comm q 6))
  rw [hdiv, hq, Int.mul_comm]

/-- Pascal's identity for choose3. -/
theorem pascal3 {n : Nat} (hn : 1 ≤ n) : choose3 n - choose2 (n - 1) = choose3 (n - 1) := by
  have h1 := six_choose3 n
  have h2 := six_choose3 (n - 1)
  have h3 := two_choose2 (n - 1)
  have hcast : ((n - 1 : Nat) : Int) = (n : Int) - 1 := by omega
  rw [hcast] at h2 h3
  grind

end Kneser3
