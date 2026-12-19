import Kneser3.Scramble

namespace Kneser3

set_option maxHeartbeats 1000000

variable {n : Nat}

theorem pHas_val (p : PairV n) (i : Fin n) :
    pHas p i ↔ i.val = p.val.1.val ∨ i.val = p.val.2.val := by
  simp [pHas, Fin.ext_iff]

theorem has1_val (x : TripleV n) (i : Fin n) :
    has1 x i ↔ i.val = x.val.1.val ∨ i.val = x.val.2.1.val ∨ i.val = x.val.2.2.val := by
  simp [has1, Fin.ext_iff]

theorem pair_ends (p : PairV n) : p.val.1 ≠ p.val.2 := by
  have h : p.val.1.val < p.val.2.val := p.property
  intro e
  have := congrArg Fin.val e
  omega

theorem triple_ne (x : TripleV n) :
    x.val.1 ≠ x.val.2.1 ∧ x.val.1 ≠ x.val.2.2 ∧ x.val.2.1 ≠ x.val.2.2 := by
  have h1 : x.val.1.val < x.val.2.1.val := x.property.1
  have h2 : x.val.2.1.val < x.val.2.2.val := x.property.2
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩ <;>
    have := congrArg Fin.val e <;> omega

theorem through2_eq (p q : PairV n) : (pHas q p.val.1 ∧ pHas q p.val.2) ↔ q = p := by
  constructor
  · intro h
    have hp : p.val.1.val < p.val.2.val := p.property
    have hq : q.val.1.val < q.val.2.val := q.property
    have h1 := (pHas_val q p.val.1).mp h.1
    have h2 := (pHas_val q p.val.2).mp h.2
    apply Subtype.ext
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  · rintro rfl
    exact ⟨Or.inl rfl, Or.inr rfl⟩

theorem through2 (i j : Fin n) (h : i ≠ j) :
    ∃ p : PairV n, ∀ q, (pHas q i ∧ pHas q j) ↔ q = p := by
  have hne : i.val ≠ j.val := fun e => h (Fin.ext e)
  by_cases k : i.val < j.val
  · exact ⟨⟨(i, j), k⟩, fun q => through2_eq ⟨(i, j), k⟩ q⟩
  · let p : PairV n := ⟨(j, i), by show j.val < i.val; omega⟩
    exact ⟨p, fun q => and_comm.trans (through2_eq p q)⟩

theorem through3_eq (x y : TripleV n) :
    (has1 y x.val.1 ∧ has1 y x.val.2.1 ∧ has1 y x.val.2.2) ↔ y = x := by
  constructor
  · intro h
    have hx1 : x.val.1.val < x.val.2.1.val := x.property.1
    have hx2 : x.val.2.1.val < x.val.2.2.val := x.property.2
    have hy1 : y.val.1.val < y.val.2.1.val := y.property.1
    have hy2 : y.val.2.1.val < y.val.2.2.val := y.property.2
    have h1 := (has1_val y x.val.1).mp h.1
    have h2 := (has1_val y x.val.2.1).mp h.2.1
    have h3 := (has1_val y x.val.2.2).mp h.2.2
    apply Subtype.ext
    exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  · rintro rfl
    exact ⟨Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩

theorem through3 (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∃ x : TripleV n, ∀ y, (has1 y i ∧ has1 y j ∧ has1 y k) ↔ y = x := by
  have h1 : i.val ≠ j.val := fun e => hij (Fin.ext e)
  have h2 : i.val ≠ k.val := fun e => hik (Fin.ext e)
  have h3 : j.val ≠ k.val := fun e => hjk (Fin.ext e)
  by_cases a : i.val < j.val
  · by_cases b : j.val < k.val
    · exact ⟨⟨(i, j, k), ⟨a, b⟩⟩, fun y => through3_eq ⟨(i, j, k), ⟨a, b⟩⟩ y⟩
    · by_cases c : i.val < k.val
      · let x : TripleV n := ⟨(i, k, j), ⟨c, by show k.val < j.val; omega⟩⟩
        refine ⟨x, fun y => ?_⟩
        rw [← through3_eq x y]
        exact ⟨fun p => ⟨p.1, p.2.2, p.2.1⟩, fun p => ⟨p.1, p.2.2, p.2.1⟩⟩
      · let x : TripleV n := ⟨(k, i, j), ⟨by show k.val < i.val; omega, a⟩⟩
        refine ⟨x, fun y => ?_⟩
        rw [← through3_eq x y]
        exact ⟨fun p => ⟨p.2.2, p.1, p.2.1⟩, fun p => ⟨p.2.1, p.2.2, p.1⟩⟩
  · by_cases b : i.val < k.val
    · let x : TripleV n := ⟨(j, i, k), ⟨by show j.val < i.val; omega, b⟩⟩
      refine ⟨x, fun y => ?_⟩
      rw [← through3_eq x y]
      exact ⟨fun p => ⟨p.2.1, p.1, p.2.2⟩, fun p => ⟨p.2.1, p.1, p.2.2⟩⟩
    · by_cases c : j.val < k.val
      · let x : TripleV n := ⟨(j, k, i), ⟨c, by show k.val < i.val; omega⟩⟩
        refine ⟨x, fun y => ?_⟩
        rw [← through3_eq x y]
        exact ⟨fun p => ⟨p.2.1, p.2.2, p.1⟩, fun p => ⟨p.2.2, p.1, p.2.1⟩⟩
      · let x : TripleV n := ⟨(k, j, i), ⟨by show k.val < j.val; omega, by show j.val < i.val; omega⟩⟩
        refine ⟨x, fun y => ?_⟩
        rw [← through3_eq x y]
        exact ⟨fun p => ⟨p.2.2, p.2.1, p.1⟩, fun p => ⟨p.2.2, p.2.1, p.1⟩⟩

/-- The three 2-element sub-pairs of a 3-subset x. -/
def p01 (x : TripleV n) : PairV n := ⟨(x.val.1, x.val.2.1), x.property.1⟩
def p02 (x : TripleV n) : PairV n := ⟨(x.val.1, x.val.2.2), Nat.lt_trans x.property.1 x.property.2⟩
def p12 (x : TripleV n) : PairV n := ⟨(x.val.2.1, x.val.2.2), x.property.2⟩

theorem subpairs_ne (x : TripleV n) :
    p01 x ≠ p02 x ∧ p01 x ≠ p12 x ∧ p02 x ≠ p12 x := by
  have hx := triple_ne x
  refine ⟨fun e => hx.2.2 (congrArg (fun p : PairV n => p.val.2) e),
          fun e => hx.1 (congrArg (fun p : PairV n => p.val.1) e),
          fun e => hx.1 (congrArg (fun p : PairV n => p.val.1) e)⟩

theorem has2_iff_subpairs (x : TripleV n) (p : PairV n) :
    has2 x p ↔ p = p01 x ∨ p = p02 x ∨ p = p12 x := by
  constructor
  · intro h
    have hx1 : x.val.1.val < x.val.2.1.val := x.property.1
    have hx2 : x.val.2.1.val < x.val.2.2.val := x.property.2
    have hp : p.val.1.val < p.val.2.val := p.property
    have h1 := (has1_val x p.val.1).mp h.1
    have h2 := (has1_val x p.val.2).mp h.2
    rcases h1 with a | a | a <;> rcases h2 with b | b | b
    · omega
    · left; apply Subtype.ext; exact Prod.ext (Fin.ext a) (Fin.ext b)
    · right; left; apply Subtype.ext; exact Prod.ext (Fin.ext a) (Fin.ext b)
    · omega
    · omega
    · right; right; apply Subtype.ext; exact Prod.ext (Fin.ext a) (Fin.ext b)
    · omega
    · omega
    · omega
  · rintro (rfl | rfl | rfl)
    · exact ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩
    · exact ⟨Or.inl rfl, Or.inr (Or.inr rfl)⟩
    · exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩

theorem rollPair (p : PairV n) (w : Fin n → Int) :
    tot (List.finRange n) (fun i => bit (pHas p i) * w i) = w p.val.1 + w p.val.2 := by
  have h (i : Fin n) : bit (pHas p i) * w i =
      bit (i = p.val.1) * w i + bit (i = p.val.2) * w i := by
    have no : ¬ (i = p.val.1 ∧ i = p.val.2) := fun q => pair_ends p (q.1.symm.trans q.2)
    unfold pHas
    rw [bit_or, bit_n no, Int.sub_zero, Int.add_mul]
  simp only [h, tadd, delta _ _ (List.nodup_finRange _) (List.mem_finRange _)]

theorem pair_two (p : PairV n) : tot (List.finRange n) (fun i => bit (pHas p i)) = 2 := by
  simpa using rollPair p (fun _ => 1)

theorem rollTriple (x : TripleV n) (w : Fin n → Int) :
    tot (List.finRange n) (fun i => bit (has1 x i) * w i) =
      w x.val.1 + w x.val.2.1 + w x.val.2.2 := by
  have hne := triple_ne x
  have h (i : Fin n) : bit (has1 x i) * w i =
      bit (i = x.val.1) * w i + bit (i = x.val.2.1) * w i + bit (i = x.val.2.2) * w i := by
    have hdisj : bit (has1 x i) =
        bit (i = x.val.1) + bit (i = x.val.2.1) + bit (i = x.val.2.2) := by
      unfold has1
      by_cases e1 : i = x.val.1
      · subst e1; simp [hne.1, hne.2.1]
      · by_cases e2 : i = x.val.2.1
        · subst e2; simp [e1, hne.2.2]
        · by_cases e3 : i = x.val.2.2
          · subst e3; simp [e1, e2]
          · simp [e1, e2, e3]
    rw [hdisj]
    grind
  simp only [h, tadd, delta _ _ (List.nodup_finRange _) (List.mem_finRange _)]

theorem triple_three (x : TripleV n) : tot (List.finRange n) (fun i => bit (has1 x i)) = 3 := by
  simpa using rollTriple x (fun _ => 1)

theorem rollTriplePairs (x : TripleV n) (w : PairV n → Int) :
    tot (pairs n) (fun p => bit (has2 x p) * w p) = w (p01 x) + w (p02 x) + w (p12 x) := by
  have hne := subpairs_ne x
  have h (p : PairV n) : bit (has2 x p) * w p =
      bit (p = p01 x) * w p + bit (p = p02 x) * w p + bit (p = p12 x) * w p := by
    have hdisj : bit (has2 x p) =
        bit (p = p01 x) + bit (p = p02 x) + bit (p = p12 x) := by
      rw [bit_iff (has2_iff_subpairs x p)]
      by_cases e1 : p = p01 x
      · subst e1; simp [hne.1, hne.2.1]
      · by_cases e2 : p = p02 x
        · subst e2; simp [e1, hne.2.2]
        · by_cases e3 : p = p12 x
          · subst e3; simp [e1, e2]
          · simp [e1, e2, e3]
    rw [hdisj]
    grind
  simp only [h, tadd, delta _ _ (pairs_nodup n) (pairs_full _)]

theorem triple_three_pairs (x : TripleV n) :
    tot (pairs n) (fun p => bit (has2 x p)) = 3 := by
  simpa using rollTriplePairs x (fun _ => 1)

theorem triple_pairs_through (x : TripleV n) (i : Fin n) :
    tot (pairs n) (fun p => bit (has2 x p) * bit (pHas p i)) = 2 * bit (has1 x i) := by
  rw [rollTriplePairs x (fun p => bit (pHas p i))]
  have hne := triple_ne x
  unfold p01 p02 p12 pHas has1
  by_cases e1 : i = x.val.1
  · subst e1; simp [hne.1, hne.2.1] <;> omega
  · by_cases e2 : i = x.val.2.1
    · subst e2; simp [e1, hne.2.2] <;> omega
    · by_cases e3 : i = x.val.2.2
      · subst e3; simp [e1, e2] <;> omega
      · simp [e1, e2, e3] <;> omega

theorem pair_common (i j : Fin n) (h : i ≠ j) :
    tot (pairs n) (fun p => bit (pHas p i ∧ pHas p j)) = 1 := by
  obtain ⟨p, hp⟩ := through2 i j h
  have hrew (q : PairV n) : bit (pHas q i ∧ pHas q j) = bit (q = p) := bit_iff (hp q)
  simp only [hrew]
  exact single p (pairs_nodup n) (pairs_full p)

theorem pair_star_card (i : Fin n) :
    tot (pairs n) (fun p => bit (pHas p i)) = (n : Int) - 1 := by
  have hpair (j : Fin n) :
      tot (pairs n) (fun p => bit (pHas p i) * bit (pHas p j)) =
      bit (j = i) * tot (pairs n) (fun p => bit (pHas p i)) + (1 - bit (j = i)) := by
    by_cases h : j = i
    · subst j
      simp [← bit_and]
    · simpa [← bit_and, h] using pair_common i j (Ne.symm h)
  have eq := swap (pairs n) (List.finRange n) (fun p j => bit (pHas p i) * bit (pHas p j))
  conv at eq => lhs; simp only [tscale, pair_two, tright]
  conv at eq => rhs; simp only [hpair, tadd, tsub, tright, tone, List.length_finRange,
    single _ (List.nodup_finRange _) (List.mem_finRange _)]
  simp only [Int.one_mul] at eq
  omega

theorem pairs_count (n : Nat) : 2 * ((pairs n).length : Int) = (n : Int) * ((n : Int) - 1) := by
  have eq := swap (pairs n) (List.finRange n) (fun p i => bit (pHas p i))
  conv at eq => lhs; simp only [pair_two, tconst]
  conv at eq => rhs; simp only [pair_star_card, tconst, List.length_finRange]
  rw [Int.mul_comm] at eq
  exact eq

theorem triple_pair_elem (p : PairV n) (k : Fin n) (hk : ¬ pHas p k) :
    tot (triples n) (fun x => bit (has2 x p ∧ has1 x k)) = 1 := by
  have h1 : p.val.1 ≠ p.val.2 := pair_ends p
  have h2 : p.val.1 ≠ k := fun e => hk (Or.inl e.symm)
  have h3 : p.val.2 ≠ k := fun e => hk (Or.inr e.symm)
  obtain ⟨x, hx⟩ := through3 p.val.1 p.val.2 k h1 h2 h3
  have hrew (y : TripleV n) : bit (has2 y p ∧ has1 y k) = bit (y = x) := by
    apply bit_iff
    unfold has2
    rw [and_assoc]
    exact hx y
  simp only [hrew]
  exact single x (triples_nodup n) (triples_full x)

theorem triple_pair_card (p : PairV n) :
    tot (triples n) (fun x => bit (has2 x p)) = (n : Int) - 2 := by
  have hterm (k : Fin n) :
      tot (triples n) (fun x => bit (has2 x p) * bit (has1 x k)) =
      bit (pHas p k) * tot (triples n) (fun x => bit (has2 x p)) + (1 - bit (pHas p k)) := by
    by_cases hk : pHas p k
    · have hsub (x : TripleV n) : bit (has2 x p) * bit (has1 x k) = bit (has2 x p) := by
        rw [← bit_and]
        apply bit_iff
        constructor
        · exact fun h => h.1
        · intro hx
          refine ⟨hx, ?_⟩
          rcases hk with rfl | rfl
          · exact hx.1
          · exact hx.2
      simp only [hsub, bit_y hk, Int.one_mul, Int.sub_self, Int.add_zero]
    · simp only [bit_n hk, Int.zero_mul, Int.sub_zero, Int.zero_add, ← bit_and]
      exact triple_pair_elem p k hk
  have eq := swap (triples n) (List.finRange n) (fun x k => bit (has2 x p) * bit (has1 x k))
  conv at eq => lhs; simp only [tscale, triple_three, tright]
  conv at eq => rhs; simp only [hterm, tadd, tsub, tright, tone, List.length_finRange, pair_two]
  omega

theorem triple_star_card (i : Fin n) :
    tot (triples n) (fun x => bit (has1 x i)) = choose2 (n - 1) := by
  have eq := swap (triples n) (pairs n) (fun x p => bit (has2 x p) * bit (pHas p i))
  conv at eq => lhs; simp only [triple_pairs_through, tscale]
  have hrhs : tot (pairs n) (fun p => tot (triples n) (fun x => bit (has2 x p) * bit (pHas p i))) =
      ((n : Int) - 1) * ((n : Int) - 2) := by
    have h1 (p : PairV n) :
        tot (triples n) (fun x => bit (has2 x p) * bit (pHas p i)) =
        bit (pHas p i) * ((n : Int) - 2) := by
      rw [tright, triple_pair_card p, Int.mul_comm]
    simp only [h1, tright, pair_star_card i]
  rw [hrhs] at eq
  have hn1 : 1 ≤ n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have h2 := two_choose2 (n - 1)
  have hcast : ((n - 1 : Nat) : Int) = (n : Int) - 1 := by omega
  rw [hcast, show ((n : Int) - 1) - 1 = (n : Int) - 2 by omega] at h2
  omega

theorem triples_count (n : Nat) :
    6 * ((triples n).length : Int) = (n : Int) * ((n : Int) - 1) * ((n : Int) - 2) := by
  by_cases hn : n = 0
  · subst hn; simp [triples, grid3]
  have eq := swap (triples n) (List.finRange n) (fun x i => bit (has1 x i))
  conv at eq => lhs; simp only [triple_three, tconst]
  conv at eq => rhs; simp only [triple_star_card, tconst, List.length_finRange]
  have h2 := two_choose2 (n - 1)
  have hcast : ((n - 1 : Nat) : Int) = (n : Int) - 1 := by omega
  rw [hcast] at h2
  grind

theorem triples_length_eq (n : Nat) : ((triples n).length : Int) = choose3 n := by
  have h1 := triples_count n
  have h2 := six_choose3 n
  omega

theorem target_formula3 {n : Nat} (hn : 1 ≤ n) :
    ((KG3 n).vs.length : Int) - choose2 (n - 1) = choose3 (n - 1) := by
  change ((triples n).length : Int) - choose2 (n - 1) = choose3 (n - 1)
  rw [triples_length_eq, pascal3 hn]

/-- Pointwise D3 U2 - U1 D2 = (n - 4) I identity on 2-subsets. -/
theorem triple_pair_inter (p q : PairV n) :
    tot (triples n) (fun x => bit (has2 x p) * bit (has2 x q)) -
    tot (List.finRange n) (fun i => bit (pHas p i) * bit (pHas q i)) =
    ((n : Int) - 4) * bit (p = q) := by
  have hp : p.val.1.val < p.val.2.val := p.property
  have hq : q.val.1.val < q.val.2.val := q.property
  by_cases heq : p = q
  · subst heq
    have h1 (x : TripleV n) : bit (has2 x p) * bit (has2 x p) = bit (has2 x p) := by
      rw [← bit_and]; exact bit_iff ⟨fun h => h.1, fun h => ⟨h, h⟩⟩
    have h2 (i : Fin n) : bit (pHas p i) * bit (pHas p i) = bit (pHas p i) := by
      rw [← bit_and]; exact bit_iff ⟨fun h => h.1, fun h => ⟨h, h⟩⟩
    simp only [h1, h2, triple_pair_card p, pair_two p, bit_y trivial, Int.mul_one]
    omega
  · rw [bit_n heq, Int.mul_zero]
    rw [rollPair p (fun i => bit (pHas q i))]
    by_cases e11 : p.val.1 = q.val.1
    · have hne : p.val.2 ≠ q.val.2 := fun e => heq (Subtype.ext (Prod.ext e11 e))
      have hnp : ¬ pHas p q.val.2 := by
        rw [pHas_val]; have := congrArg Fin.val e11; have : p.val.2.val ≠ q.val.2.val := fun e => hne (Fin.ext e); omega
      have hnq : ¬ pHas q p.val.2 := by
        rw [pHas_val]; have := congrArg Fin.val e11; have : p.val.2.val ≠ q.val.2.val := fun e => hne (Fin.ext e); omega
      have hrew (x : TripleV n) : bit (has2 x p) * bit (has2 x q) = bit (has2 x p ∧ has1 x q.val.2) := by
        rw [← bit_and]; apply bit_iff; unfold has2
        constructor
        · exact fun h => ⟨h.1, h.2.2⟩
        · exact fun h => ⟨h.1, e11 ▸ h.1.1, h.2⟩
      have hqy : pHas q p.val.1 := Or.inl e11
      simp only [hrew, triple_pair_elem p q.val.2 hnp, bit_y hqy, bit_n hnq]
      omega
    · by_cases e12 : p.val.1 = q.val.2
      · have hnp : ¬ pHas p q.val.1 := by
          rw [pHas_val]; have := congrArg Fin.val e12; omega
        have hnq : ¬ pHas q p.val.2 := by
          rw [pHas_val]; have := congrArg Fin.val e12; omega
        have hrew (x : TripleV n) : bit (has2 x p) * bit (has2 x q) = bit (has2 x p ∧ has1 x q.val.1) := by
          rw [← bit_and]; apply bit_iff; unfold has2
          constructor
          · exact fun h => ⟨h.1, h.2.1⟩
          · exact fun h => ⟨h.1, h.2, e12 ▸ h.1.1⟩
        have hqy : pHas q p.val.1 := Or.inr e12
        simp only [hrew, triple_pair_elem p q.val.1 hnp, bit_y hqy, bit_n hnq]
        omega
      · by_cases e21 : p.val.2 = q.val.1
        · have hnp : ¬ pHas p q.val.2 := by
            rw [pHas_val]; have := congrArg Fin.val e21; omega
          have hnq : ¬ pHas q p.val.1 := by
            rw [pHas_val]; have := congrArg Fin.val e21; omega
          have hrew (x : TripleV n) : bit (has2 x p) * bit (has2 x q) = bit (has2 x p ∧ has1 x q.val.2) := by
            rw [← bit_and]; apply bit_iff; unfold has2
            constructor
            · exact fun h => ⟨h.1, h.2.2⟩
            · exact fun h => ⟨h.1, e21 ▸ h.1.2, h.2⟩
          have hqy : pHas q p.val.2 := Or.inl e21
          simp only [hrew, triple_pair_elem p q.val.2 hnp, bit_n hnq, bit_y hqy]
          omega
        · by_cases e22 : p.val.2 = q.val.2
          · have hne : p.val.1 ≠ q.val.1 := fun e => heq (Subtype.ext (Prod.ext e e22))
            have hnp : ¬ pHas p q.val.1 := by
              rw [pHas_val]; have := congrArg Fin.val e22; have : p.val.1.val ≠ q.val.1.val := fun e => hne (Fin.ext e); omega
            have hnq : ¬ pHas q p.val.1 := by
              rw [pHas_val]; have := congrArg Fin.val e22; have : p.val.1.val ≠ q.val.1.val := fun e => hne (Fin.ext e); omega
            have hrew (x : TripleV n) : bit (has2 x p) * bit (has2 x q) = bit (has2 x p ∧ has1 x q.val.1) := by
              rw [← bit_and]; apply bit_iff; unfold has2
              constructor
              · exact fun h => ⟨h.1, h.2.1⟩
              · exact fun h => ⟨h.1, h.2, e22 ▸ h.1.2⟩
            have hqy : pHas q p.val.2 := Or.inr e22
            simp only [hrew, triple_pair_elem p q.val.1 hnp, bit_n hnq, bit_y hqy]
            omega
          · have hnq1 : ¬ pHas q p.val.1 := by intro h; rcases h with h | h <;> contradiction
            have hnq2 : ¬ pHas q p.val.2 := by intro h; rcases h with h | h <;> contradiction
            have hzero (x : TripleV n) : bit (has2 x p) * bit (has2 x q) = 0 := by
              rw [← bit_and]
              apply bit_n
              intro h
              have hx1 := (has1_val x p.val.1).mp h.1.1
              have hx2 := (has1_val x p.val.2).mp h.1.2
              have hx3 := (has1_val x q.val.1).mp h.2.1
              have hx4 := (has1_val x q.val.2).mp h.2.2
              have n11 : p.val.1.val ≠ q.val.1.val := fun e => e11 (Fin.ext e)
              have n12 : p.val.1.val ≠ q.val.2.val := fun e => e12 (Fin.ext e)
              have n21 : p.val.2.val ≠ q.val.1.val := fun e => e21 (Fin.ext e)
              have n22 : p.val.2.val ≠ q.val.2.val := fun e => e22 (Fin.ext e)
              omega
            simp only [hzero, tzero, bit_n hnq1, bit_n hnq2]
            omega

theorem triple_elem_inter (i j : Fin n) :
    tot (triples n) (fun x => bit (has1 x i) * bit (has1 x j)) =
    bit (i = j) * choose2 (n - 1) + (1 - bit (i = j)) * ((n : Int) - 2) := by
  by_cases h : i = j
  · subst h
    have hrew (x : TripleV n) : bit (has1 x i) * bit (has1 x i) = bit (has1 x i) := by
      rw [← bit_and]; exact bit_iff ⟨fun p => p.1, fun p => ⟨p, p⟩⟩
    simp only [hrew, triple_star_card i, bit_y trivial]
    omega
  · obtain ⟨p, hp⟩ := through2 i j h
    have h12 : (p.val.1 = i ∧ p.val.2 = j) ∨ (p.val.1 = j ∧ p.val.2 = i) := by
      have hi := (hp p).mpr rfl
      rcases hi.1 with a | a <;> rcases hi.2 with b | b
      · exact False.elim (h (a.trans b.symm))
      · exact Or.inl ⟨a.symm, b.symm⟩
      · exact Or.inr ⟨b.symm, a.symm⟩
      · exact False.elim (h (a.trans b.symm))
    have hrew (x : TripleV n) : bit (has1 x i) * bit (has1 x j) = bit (has2 x p) := by
      rw [← bit_and]; apply bit_iff; unfold has2
      rcases h12 with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [e1, e2]
      · rw [e1, e2]; exact and_comm
    simp only [hrew, triple_pair_card p, bit_n h]
    omega

theorem pair_elem_inter (i j : Fin n) :
    tot (pairs n) (fun p => bit (pHas p i) * bit (pHas p j)) =
    bit (i = j) * ((n : Int) - 1) + (1 - bit (i = j)) := by
  by_cases h : i = j
  · subst h
    have hrew (p : PairV n) : bit (pHas p i) * bit (pHas p i) = bit (pHas p i) := by
      rw [← bit_and]; exact bit_iff ⟨fun q => q.1, fun q => ⟨q, q⟩⟩
    simp only [hrew, pair_star_card i, bit_y trivial]
    omega
  · simp only [← bit_and, pair_common i j h, bit_n h]
    omega

theorem edge3_iff (x y : TripleV n) :
    (KG3 n).edge x y = true ↔ ¬ has1 y x.val.1 ∧ ¬ has1 y x.val.2.1 ∧ ¬ has1 y x.val.2.2 := by
  change disj3 x y = true ↔ _
  simp [disj3, has1, not_or, and_assoc]

/-- Exact inclusion-exclusion expansion of adjacency in KG(n, 3). -/
theorem adj_ie (x y : TripleV n) :
    adj (KG3 n) x y =
      1 - tot (List.finRange n) (fun i => bit (has1 x i) * bit (has1 y i))
        + tot (pairs n) (fun p => bit (has2 x p) * bit (has2 y p))
        - bit (y = x) := by
  rw [rollTriple x (fun i => bit (has1 y i)),
      rollTriplePairs x (fun p => bit (has2 y p)),
      ← bit_iff (through3_eq x y)]
  unfold p01 p02 p12 has2 adj
  simp only [bit_and]
  by_cases h1 : has1 y x.val.1 <;> by_cases h2 : has1 y x.val.2.1 <;> by_cases h3 : has1 y x.val.2.2
  · have he : (KG3 n).edge x y = false := by
      cases h : (KG3 n).edge x y
      · rfl
      · exact False.elim (((edge3_iff x y).mp h).1 h1)
    simp [he, h1, h2, h3] <;> omega
  · have he : (KG3 n).edge x y = false := by
      cases h : (KG3 n).edge x y
      · rfl
      · exact False.elim (((edge3_iff x y).mp h).1 h1)
    simp [he, h1, h2, h3] <;> omega
  · have he : (KG3 n).edge x y = false := by
      cases h : (KG3 n).edge x y
      · rfl
      · exact False.elim (((edge3_iff x y).mp h).1 h1)
    simp [he, h1, h2, h3] <;> omega
  · have he : (KG3 n).edge x y = false := by
      cases h : (KG3 n).edge x y
      · rfl
      · exact False.elim (((edge3_iff x y).mp h).1 h1)
    simp [he, h1, h2, h3] <;> omega
  · have he : (KG3 n).edge x y = false := by
      cases h : (KG3 n).edge x y
      · rfl
      · exact False.elim (((edge3_iff x y).mp h).2.1 h2)
    simp [he, h1, h2, h3] <;> omega
  · have he : (KG3 n).edge x y = false := by
      cases h : (KG3 n).edge x y
      · rfl
      · exact False.elim (((edge3_iff x y).mp h).2.1 h2)
    simp [he, h1, h2, h3] <;> omega
  · have he : (KG3 n).edge x y = false := by
      cases h : (KG3 n).edge x y
      · rfl
      · exact False.elim (((edge3_iff x y).mp h).2.2 h3)
    simp [he, h1, h2, h3] <;> omega
  · have he : (KG3 n).edge x y = true := (edge3_iff x y).mpr ⟨h1, h2, h3⟩
    simp [he, h1, h2, h3] <;> omega

theorem degree_formula3 (hn : 3 ≤ n) (x : TripleV n) :
    tot (KG3 n).vs (adj (KG3 n) x) = choose3 (n - 3) := by
  conv => lhs; arg 2; ext y; rw [adj_ie x y]
  rw [tsub, tadd, tsub, tone, single x (KG3 n).nodup ((KG3 n).full x)]
  have s1 : tot (KG3 n).vs (fun y => tot (List.finRange n) (fun i => bit (has1 x i) * bit (has1 y i))) =
      3 * choose2 (n - 1) := by
    rw [swap]
    have h1 (i : Fin n) : tot (KG3 n).vs (fun y => bit (has1 x i) * bit (has1 y i)) =
        bit (has1 x i) * choose2 (n - 1) := by
      rw [tscale]; exact congrArg (bit (has1 x i) * ·) (triple_star_card i)
    simp only [h1, tright, triple_three x]
  have s2 : tot (KG3 n).vs (fun y => tot (pairs n) (fun p => bit (has2 x p) * bit (has2 y p))) =
      3 * ((n : Int) - 2) := by
    rw [swap]
    have h2 (p : PairV n) : tot (KG3 n).vs (fun y => bit (has2 x p) * bit (has2 y p)) =
        bit (has2 x p) * ((n : Int) - 2) := by
      rw [tscale]; exact congrArg (bit (has2 x p) * ·) (triple_pair_card p)
    simp only [h2, tright, triple_three_pairs x]
  rw [s1, s2]
  change ((triples n).length : Int) - 3 * choose2 (n - 1) + 3 * ((n : Int) - 2) - 1 = choose3 (n - 3)
  have hv := triples_count n
  have h2 := two_choose2 (n - 1)
  have h3 := six_choose3 (n - 3)
  have hc1 : ((n - 1 : Nat) : Int) = (n : Int) - 1 := by omega
  have hc3 : ((n - 3 : Nat) : Int) = (n : Int) - 3 := by omega
  rw [hc1] at h2
  rw [hc3] at h3
  grind

end Kneser3
