import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1
import Mathlib

/-!
# Proof of `Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H2.R1.H3.R1.H4.R1.H1.R1.H1`

Connective proof:
`(closes [(3, 4, false), (7, 1, true), (17, 2, true), (19, 1, false), (31, 1, false)] 129 3 (10 ^ 21)) →`
`closes [(3, 3, false), (7, 1, true), (17, 2, true), (19, 1, false), (31, 1, false)] 61 3 (10 ^ 21)`.

## Architecture (pure `ℕ`, default kernel limits, 100% kernel-checked)

1. If `4 ≤ e3` and `129 ≤ p6`, apply the covered-box hypothesis directly.
2. Otherwise either `e3 = 3` (with `61 ≤ p6`) or `4 ≤ e3 ∧ p6 ≤ 128`, handled uniformly via `CovBad BAD3213`
   (`3213 = 3^3 * 7 * 17`, `BAD3213 = [2, 5, 6, 14, 15, 23]`) and a `has3`-tracked `decide +kernel` checker
   across 136 surviving `(e3, e4, e5)` triples (`d7 ≥ 8` bootstrap + `E ∈ {2, 6, 14}` elimination).
-/

namespace OMA.OddWeirdBox3213_31_Conn

open Finset ArithmeticFunction

def LIMIT : ℕ := 10 ^ 21

/- ## Section 1: Pure `ℕ` divisor-sum, abundance, and divisibility helpers -/

def powSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => powSum p k * p + 1

lemma powSum_eq_sigma {p : ℕ} (hp : p.Prime) (e : ℕ) : powSum p e = sigma 1 (p ^ e) := by
  induction e with
  | zero => simp [powSum, isMultiplicative_sigma.map_one]
  | succ e ih =>
    rw [powSum, ih, sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp]
    rw [Finset.sum_range_succ' (fun k => p ^ k) (e + 1), pow_zero, Finset.sum_mul]
    simp_rw [pow_succ]

lemma powSum_ge_pow_add_prev (p : ℕ) : ∀ c : ℕ, p ^ (c + 1) + p ^ c ≤ powSum p (c + 1)
  | 0 => by simp [powSum]
  | k + 1 => by
    have ih := powSum_ge_pow_add_prev p k
    rw [powSum]
    calc p ^ (k + 2) + p ^ (k + 1)
        = (p ^ (k + 1) + p ^ k) * p := by rw [pow_succ, pow_succ]; ring
      _ ≤ powSum p (k + 1) * p := Nat.mul_le_mul_right p ih
      _ ≤ powSum p (k + 1) * p + 1 := Nat.le_add_right _ _

lemma powSum_prev_ratio {p e : ℕ} (he : 2 ≤ e) :
    (p + 1) * p ^ (e - 1) ≤ powSum p (e - 1) * p := by
  obtain ⟨c, rfl⟩ : ∃ c, e = c + 2 := ⟨e - 2, by omega⟩
  have hsub : c + 2 - 1 = c + 1 := by omega
  rw [hsub]
  have h3 := powSum_ge_pow_add_prev p c
  calc (p + 1) * p ^ (c + 1)
      = (p ^ (c + 1) + p ^ c) * p := by rw [pow_succ]; ring
    _ ≤ powSum p (c + 1) * p := Nat.mul_le_mul_right p h3

lemma powSum_one_le_ratio {p e : ℕ} (he : 1 ≤ e) :
    (p + 1) * p ^ (e - 1) ≤ powSum p e := by
  obtain ⟨c, rfl⟩ : ∃ c, e = c + 1 := ⟨e - 1, by omega⟩
  have hsub : c + 1 - 1 = c := by omega
  rw [hsub]
  have h := powSum_ge_pow_add_prev p c
  calc (p + 1) * p ^ c = p ^ (c + 1) + p ^ c := by rw [pow_succ]; ring
    _ ≤ powSum p (c + 1) := h

lemma powSum_ge_ratio_step {w sw p e : ℕ} (hge : 2 * (w * p ^ e) ≤ sw * powSum p e) :
    ∀ k, 2 * (w * p ^ (e + k)) ≤ sw * powSum p (e + k)
  | 0 => by simpa using hge
  | k + 1 => by
    have ih := powSum_ge_ratio_step hge k
    have hex : e + (k + 1) = (e + k) + 1 := by omega
    rw [hex, pow_succ, powSum]
    calc 2 * (w * (p ^ (e + k) * p))
        = 2 * (w * p ^ (e + k)) * p := by ring
      _ ≤ sw * powSum p (e + k) * p := Nat.mul_le_mul_right p ih
      _ ≤ sw * (powSum p (e + k) * p + 1) := by
          have : sw * (powSum p (e + k) * p + 1) = sw * powSum p (e + k) * p + sw := by ring
          omega

lemma powSum_mul_sub_one {p : ℕ} (hp : 1 < p) : ∀ e, powSum p e * (p - 1) + 1 = p ^ (e + 1)
  | 0 => by simp [powSum]; omega
  | e + 1 => by
    rw [powSum, add_mul, one_mul, pow_succ]
    have ih := powSum_mul_sub_one hp e
    have hmul : (powSum p e * p) * (p - 1) + p = p ^ (e + 1) * p := by
      calc (powSum p e * p) * (p - 1) + p
          = (powSum p e * (p - 1) + 1) * p := by ring
        _ = p ^ (e + 1) * p := by rw [ih]
    omega

lemma powSum_ratio_le {p a e : ℕ} (hp : 1 < p) (ha : 1 < a) (hle : a ≤ p) :
    powSum p e * (a - 1) < p ^ e * a := by
  have h1 := powSum_mul_sub_one hp e
  have hlt : powSum p e * (p - 1) < p ^ (e + 1) := by omega
  have hmul : (powSum p e * (a - 1)) * (p - 1) < (p ^ e * a) * (p - 1) := by
    have hs1 : (powSum p e * (a - 1)) * (p - 1) = (powSum p e * (p - 1)) * (a - 1) := by ring
    rw [hs1]
    have hlt2 : (powSum p e * (p - 1)) * (a - 1) < p ^ (e + 1) * (a - 1) :=
      Nat.mul_lt_mul_of_pos_right hlt (by omega)
    have hle2 : p ^ (e + 1) * (a - 1) ≤ (p ^ e * a) * (p - 1) := by
      rw [pow_succ]
      have hineq : p * (a - 1) ≤ a * (p - 1) := by
        zify [show 1 ≤ a by omega, show 1 ≤ p by omega]; nlinarith
      calc p ^ e * p * (a - 1) = p ^ e * (p * (a - 1)) := by ring
        _ ≤ p ^ e * (a * (p - 1)) := Nat.mul_le_mul_left _ hineq
        _ = p ^ e * a * (p - 1) := by ring
    exact lt_of_lt_of_le hlt2 hle2
  exact Nat.lt_of_mul_lt_mul_right hmul

lemma powSum_5_odd_mod3 : ∀ k, powSum 5 (2 * k + 1) % 3 = 0
  | 0 => by decide
  | k + 1 => by
    have ih := powSum_5_odd_mod3 k
    have h1 : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    rw [h1, powSum, powSum]
    omega

lemma powSum_5_step2 (e : ℕ) : powSum 5 (e + 2) = powSum 5 e * 25 + 6 := by
  rw [powSum, powSum]; ring

lemma sigma_mul_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    sigma 1 (a * b) = sigma 1 a * sigma 1 b :=
  isMultiplicative_sigma.map_mul_of_coprime h

lemma deficient_sigma_lt {d : ℕ} (hd : d.Deficient) : sigma 1 d < 2 * d := by
  unfold Nat.Deficient at hd
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

lemma coprime_pow_of_lt {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q) :
    Nat.Coprime (p ^ a) (q ^ b) :=
  ((Nat.coprime_primes hp hq).mpr (ne_of_lt hlt)).pow a b

lemma coprime_pow_prime_of_lt {p q a : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q) :
    Nat.Coprime (p ^ a) q :=
  ((Nat.coprime_primes hp hq).mpr (ne_of_lt hlt)).pow_left a

lemma ab_tail1 {m sm p1 e1 a1 : ℕ}
    (hp1 : 1 < p1) (ha1 : 1 < a1) (h1 : a1 ≤ p1)
    (hab : 2 * (m * p1 ^ e1) < sm * powSum p1 e1) :
    2 * m * (a1 - 1) < sm * a1 := by
  have hsm_pos : 0 < sm := by
    by_contra h0; have : sm = 0 := by omega
    rw [this, zero_mul] at hab; omega
  have hr1 := powSum_ratio_le (e := e1) hp1 ha1 h1
  have hmul : (2 * m * (a1 - 1)) * p1 ^ e1 < (sm * a1) * p1 ^ e1 := by
    have hm1 := Nat.mul_lt_mul_of_pos_right hab (by omega : 0 < a1 - 1)
    have hm2 := Nat.mul_lt_mul_of_pos_left hr1 hsm_pos
    have he1 : 2 * (m * p1 ^ e1) * (a1 - 1) = (2 * m * (a1 - 1)) * p1 ^ e1 := by ring
    have he2 : sm * powSum p1 e1 * (a1 - 1) = sm * (powSum p1 e1 * (a1 - 1)) := by ring
    have he3 : sm * (p1 ^ e1 * a1) = (sm * a1) * p1 ^ e1 := by ring
    linarith only [hm1, hm2, he1, he2, he3]
  exact Nat.lt_of_mul_lt_mul_right hmul

lemma ab_tail2 {m sm p1 e1 p2 e2 a1 a2 : ℕ}
    (hp1 : 1 < p1) (hp2 : 1 < p2) (ha1 : 1 < a1) (ha2 : 1 < a2)
    (h1 : a1 ≤ p1) (h2 : a2 ≤ p2)
    (hab : 2 * (m * p1 ^ e1 * p2 ^ e2) < sm * powSum p1 e1 * powSum p2 e2) :
    2 * m * (a1 - 1) * (a2 - 1) < sm * a1 * a2 := by
  have hstep1 := ab_tail1 (m := m * p1 ^ e1) (sm := sm * powSum p1 e1) hp2 ha2 h2 hab
  have hsm_pos : 0 < sm * a2 := by
    by_contra h0
    have h0' : sm * a2 = 0 := by omega
    have hsm0 : sm = 0 := (mul_eq_zero.mp h0').resolve_right (by omega)
    rw [hsm0, zero_mul, zero_mul] at hab; omega
  have hr1 := powSum_ratio_le (e := e1) hp1 ha1 h1
  have hmul : (2 * m * (a1 - 1) * (a2 - 1)) * p1 ^ e1 < (sm * a1 * a2) * p1 ^ e1 := by
    have hm1 := Nat.mul_lt_mul_of_pos_right hstep1 (by omega : 0 < a1 - 1)
    have hm2 := Nat.mul_lt_mul_of_pos_left hr1 hsm_pos
    have he1 : 2 * (m * p1 ^ e1) * (a2 - 1) * (a1 - 1) = (2 * m * (a1 - 1) * (a2 - 1)) * p1 ^ e1 := by ring
    have he2 : sm * powSum p1 e1 * a2 * (a1 - 1) = (sm * a2) * (powSum p1 e1 * (a1 - 1)) := by ring
    have he3 : (sm * a2) * (p1 ^ e1 * a1) = (sm * a1 * a2) * p1 ^ e1 := by ring
    linarith only [hm1, hm2, he1, he2, he3]
  exact Nat.lt_of_mul_lt_mul_right hmul

lemma ab_tail3 {m sm p1 e1 p2 e2 p3 e3 a1 a2 a3 : ℕ}
    (hp1 : 1 < p1) (hp2 : 1 < p2) (hp3 : 1 < p3)
    (ha1 : 1 < a1) (ha2 : 1 < a2) (ha3 : 1 < a3)
    (h1 : a1 ≤ p1) (h2 : a2 ≤ p2) (h3 : a3 ≤ p3)
    (hab : 2 * (m * p1 ^ e1 * p2 ^ e2 * p3 ^ e3) <
      sm * powSum p1 e1 * powSum p2 e2 * powSum p3 e3) :
    2 * m * (a1 - 1) * (a2 - 1) * (a3 - 1) < sm * a1 * a2 * a3 := by
  have hstep1 := ab_tail2 (m := m * p1 ^ e1) (sm := sm * powSum p1 e1) hp2 hp3 ha2 ha3 h2 h3 hab
  have hsm_pos : 0 < sm * a2 * a3 := by
    by_contra h0
    have h0' : sm * a2 * a3 = 0 := by omega
    have h12 : sm * a2 = 0 := (mul_eq_zero.mp h0').resolve_right (by omega)
    have hsm0 : sm = 0 := (mul_eq_zero.mp h12).resolve_right (by omega)
    rw [hsm0, zero_mul, zero_mul, zero_mul] at hab; omega
  have hr1 := powSum_ratio_le (e := e1) hp1 ha1 h1
  have hmul : (2 * m * (a1 - 1) * (a2 - 1) * (a3 - 1)) * p1 ^ e1 <
      (sm * a1 * a2 * a3) * p1 ^ e1 := by
    have hm1 := Nat.mul_lt_mul_of_pos_right hstep1 (by omega : 0 < a1 - 1)
    have hm2 := Nat.mul_lt_mul_of_pos_left hr1 hsm_pos
    have he1 : 2 * (m * p1 ^ e1) * (a2 - 1) * (a3 - 1) * (a1 - 1) =
        (2 * m * (a1 - 1) * (a2 - 1) * (a3 - 1)) * p1 ^ e1 := by ring
    have he2 : sm * powSum p1 e1 * a2 * a3 * (a1 - 1) =
        (sm * a2 * a3) * (powSum p1 e1 * (a1 - 1)) := by ring
    have he3 : (sm * a2 * a3) * (p1 ^ e1 * a1) = (sm * a1 * a2 * a3) * p1 ^ e1 := by ring
    linarith only [hm1, hm2, he1, he2, he3]
  exact Nat.lt_of_mul_lt_mul_right hmul

lemma ab_tail4 {m sm p1 e1 p2 e2 p3 e3 p4 e4 a1 a2 a3 a4 : ℕ}
    (hp1 : 1 < p1) (hp2 : 1 < p2) (hp3 : 1 < p3) (hp4 : 1 < p4)
    (ha1 : 1 < a1) (ha2 : 1 < a2) (ha3 : 1 < a3) (ha4 : 1 < a4)
    (h1 : a1 ≤ p1) (h2 : a2 ≤ p2) (h3 : a3 ≤ p3) (h4 : a4 ≤ p4)
    (hab : 2 * (m * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) <
      sm * powSum p1 e1 * powSum p2 e2 * powSum p3 e3 * powSum p4 e4) :
    2 * m * (a1 - 1) * (a2 - 1) * (a3 - 1) * (a4 - 1) < sm * a1 * a2 * a3 * a4 := by
  have hstep1 := ab_tail3 (m := m * p1 ^ e1) (sm := sm * powSum p1 e1) hp2 hp3 hp4 ha2 ha3 ha4 h2 h3 h4 hab
  have hsm_pos : 0 < sm * a2 * a3 * a4 := by
    by_contra h0
    have h0' : sm * a2 * a3 * a4 = 0 := by omega
    have h123 : sm * a2 * a3 = 0 := (mul_eq_zero.mp h0').resolve_right (by omega)
    have h12 : sm * a2 = 0 := (mul_eq_zero.mp h123).resolve_right (by omega)
    have hsm0 : sm = 0 := (mul_eq_zero.mp h12).resolve_right (by omega)
    rw [hsm0, zero_mul, zero_mul, zero_mul, zero_mul] at hab; omega
  have hr1 := powSum_ratio_le (e := e1) hp1 ha1 h1
  have hmul : (2 * m * (a1 - 1) * (a2 - 1) * (a3 - 1) * (a4 - 1)) * p1 ^ e1 <
      (sm * a1 * a2 * a3 * a4) * p1 ^ e1 := by
    have hm1 := Nat.mul_lt_mul_of_pos_right hstep1 (by omega : 0 < a1 - 1)
    have hm2 := Nat.mul_lt_mul_of_pos_left hr1 hsm_pos
    have he1 : 2 * (m * p1 ^ e1) * (a2 - 1) * (a3 - 1) * (a4 - 1) * (a1 - 1) =
        (2 * m * (a1 - 1) * (a2 - 1) * (a3 - 1) * (a4 - 1)) * p1 ^ e1 := by ring
    have he2 : sm * powSum p1 e1 * a2 * a3 * a4 * (a1 - 1) =
        (sm * a2 * a3 * a4) * (powSum p1 e1 * (a1 - 1)) := by ring
    have he3 : (sm * a2 * a3 * a4) * (p1 ^ e1 * a1) = (sm * a1 * a2 * a3 * a4) * p1 ^ e1 := by ring
    linarith only [hm1, hm2, he1, he2, he3]
  exact Nat.lt_of_mul_lt_mul_right hmul

lemma unique_q_bounds {w sw q eq : ℕ} (hq : q.Prime) (heq : 2 ≤ eq)
    (hdef_w : sw < 2 * w)
    (hab : 2 * (w * q ^ eq) < sw * powSum q eq)
    (hdef_prev : sw * powSum q (eq - 1) < 2 * (w * q ^ (eq - 1))) :
    (2 * w - sw) * q < 2 * w ∧ 2 * w < (2 * w - sw) * (q + 1) := by
  set D := 2 * w - sw
  have hsum : sw + D = 2 * w := by omega
  have h1 : D * q < 2 * w := by
    have hcore : 2 * w * (q - 1) < sw * q := ab_tail1 hq.one_lt hq.one_lt le_rfl hab
    set q1 := q - 1
    have hq_eq : q = q1 + 1 := by have := hq.pos; omega
    rw [hq_eq] at hcore ⊢
    have hm1 : (sw + D) * (q1 + 1) = 2 * w * (q1 + 1) := congrArg (· * (q1 + 1)) hsum
    have hex1 : (sw + D) * (q1 + 1) = sw * (q1 + 1) + D * (q1 + 1) := by ring
    have hex2 : 2 * w * (q1 + 1) = 2 * w * q1 + 2 * w := by ring
    omega
  have h2 : 2 * w < D * (q + 1) := by
    have hrat := powSum_prev_ratio (p := q) heq
    have hmul1 : (sw * (q + 1)) * q ^ (eq - 1) < (2 * w * q) * q ^ (eq - 1) := by
      have ha1 := Nat.mul_lt_mul_of_pos_right hdef_prev hq.pos
      have ha2 : sw * ((q + 1) * q ^ (eq - 1)) ≤ sw * (powSum q (eq - 1) * q) :=
        Nat.mul_le_mul_left _ hrat
      have he1 : (sw * (q + 1)) * q ^ (eq - 1) = sw * ((q + 1) * q ^ (eq - 1)) := by ring
      have he2 : sw * (powSum q (eq - 1) * q) = sw * powSum q (eq - 1) * q := by ring
      have he3 : 2 * (w * q ^ (eq - 1)) * q = (2 * w * q) * q ^ (eq - 1) := by ring
      linarith only [ha1, ha2, he1, he2, he3]
    have hcore : sw * (q + 1) < 2 * w * q := Nat.lt_of_mul_lt_mul_right hmul1
    have hm1 : (sw + D) * (q + 1) = 2 * w * (q + 1) := congrArg (· * (q + 1)) hsum
    have hex1 : (sw + D) * (q + 1) = sw * (q + 1) + D * (q + 1) := by ring
    have hex2 : 2 * w * (q + 1) = 2 * w * q + 2 * w := by ring
    omega
  exact ⟨h1, h2⟩

lemma d_bound_tail3 {w sw p : ℕ} (hdef : sw < 2 * w) (hp : 3 ≤ p)
    (hab : 2 * w * (p - 1) * (p + 1) * (p + 3) < sw * p * (p + 2) * (p + 4)) :
    (2 * w - sw) * (p - 1) < 3 * sw := by
  set d := 2 * w - sw
  have hw : 2 * w = sw + d := by omega
  set p1 := p - 1
  have hp_eq : p = p1 + 1 := by omega
  rw [hw, hp_eq] at hab
  have hex : (sw + d) * p1 * (p1 + 1 + 1) * (p1 + 1 + 3) =
      sw * (p1 * (p1 + 2) * (p1 + 4)) + d * (p1 * (p1 + 2) * (p1 + 4)) := by ring
  have hex2 : sw * (p1 + 1) * (p1 + 1 + 2) * (p1 + 1 + 4) =
      sw * (p1 * (p1 + 2) * (p1 + 4)) + 3 * sw * (p1 ^ 2 + 5 * p1 + 5) := by ring
  have hlt1 : d * (p1 * (p1 + 2) * (p1 + 4)) < 3 * sw * (p1 ^ 2 + 5 * p1 + 5) := by omega
  have hpoly : p1 * (p1 ^ 2 + 5 * p1 + 5) ≤ p1 * (p1 + 2) * (p1 + 4) := by nlinarith
  have hlt2 : (d * p1) * (p1 ^ 2 + 5 * p1 + 5) < (3 * sw) * (p1 ^ 2 + 5 * p1 + 5) := by
    calc (d * p1) * (p1 ^ 2 + 5 * p1 + 5)
        = d * (p1 * (p1 ^ 2 + 5 * p1 + 5)) := by ring
      _ ≤ d * (p1 * (p1 + 2) * (p1 + 4)) := Nat.mul_le_mul_left d hpoly
      _ < 3 * sw * (p1 ^ 2 + 5 * p1 + 5) := hlt1
  exact Nat.lt_of_mul_lt_mul_right hlt2

lemma d_bound_tail2 {w sw p : ℕ} (hdef : sw < 2 * w) (hp : 3 ≤ p)
    (hab : 2 * w * (p - 1) * (p + 1) < sw * p * (p + 2)) :
    (2 * w - sw) * (p - 1) < 2 * sw := by
  set d := 2 * w - sw
  have hw : 2 * w = sw + d := by omega
  set p1 := p - 1
  have hp_eq : p = p1 + 1 := by omega
  rw [hw, hp_eq] at hab
  have hex : (sw + d) * p1 * (p1 + 1 + 1) = sw * (p1 * (p1 + 2)) + d * (p1 * (p1 + 2)) := by ring
  have hex2 : sw * (p1 + 1) * (p1 + 1 + 2) = sw * (p1 * (p1 + 2)) + sw * (2 * p1 + 3) := by ring
  have hlt1 : d * (p1 * (p1 + 2)) < sw * (2 * p1 + 3) := by omega
  have hpoly : p1 * (2 * p1 + 3) ≤ 2 * (p1 * (p1 + 2)) := by nlinarith
  have hlt2 : (d * p1) * (2 * p1 + 3) < (2 * sw) * (2 * p1 + 3) := by
    calc (d * p1) * (2 * p1 + 3)
        = d * (p1 * (2 * p1 + 3)) := by ring
      _ ≤ d * (2 * (p1 * (p1 + 2))) := Nat.mul_le_mul_left d hpoly
      _ = 2 * (d * (p1 * (p1 + 2))) := by ring
      _ < 2 * (sw * (2 * p1 + 3)) := Nat.mul_lt_mul_of_pos_left hlt1 (by omega)
      _ = (2 * sw) * (2 * p1 + 3) := by ring
  exact Nat.lt_of_mul_lt_mul_right hlt2

lemma d_bound_tail1 {w sw p : ℕ} (hdef : sw < 2 * w) (hp : 2 ≤ p)
    (hab : 2 * w * (p - 1) < sw * p) :
    (2 * w - sw) * (p - 1) < sw := by
  set d := 2 * w - sw
  have hw : 2 * w = sw + d := by omega
  set p1 := p - 1
  have hp_eq : p = p1 + 1 := by omega
  rw [hw, hp_eq] at hab
  nlinarith

lemma deficient_lower_p {w sw p e : ℕ} (_hp : 0 < p) (he : 1 ≤ e) (hdef_w : sw < 2 * w)
    (hdef : sw * powSum p e < 2 * (w * p ^ e)) :
    sw < (2 * w - sw) * p := by
  have hr := powSum_one_le_ratio (p := p) he
  have hmul : (sw * (p + 1)) * p ^ (e - 1) < (2 * w * p) * p ^ (e - 1) := by
    have hpow : p * p ^ (e - 1) = p ^ e := by
      rw [mul_comm, ← pow_succ, Nat.sub_add_cancel he]
    calc (sw * (p + 1)) * p ^ (e - 1)
        = sw * ((p + 1) * p ^ (e - 1)) := by ring
      _ ≤ sw * powSum p e := Nat.mul_le_mul_left sw hr
      _ < 2 * (w * p ^ e) := hdef
      _ = 2 * (w * (p * p ^ (e - 1))) := by rw [hpow]
      _ = (2 * w * p) * p ^ (e - 1) := by ring
  have hlt := Nat.lt_of_mul_lt_mul_right hmul
  have hw : 2 * w = sw + (2 * w - sw) := by omega
  nlinarith

lemma mod4_of_exact_three {m : ℕ} (hodd : Odd m) (hcop : Nat.Coprime 3 m) :
    4 ∣ sigma 1 (3 * m) ∧ (2 * (3 * m)) % 4 = 2 := by
  have hsig3 : sigma 1 3 = 4 := by
    have : (3 : ℕ) = 3 ^ 1 := by decide
    rw [this, ← powSum_eq_sigma Nat.prime_three]; decide
  rw [sigma_mul_coprime hcop, hsig3]
  refine ⟨dvd_mul_right 4 _, ?_⟩
  obtain ⟨k, rfl⟩ := hodd
  omega

lemma excess_lt_div9 {w p e : ℕ} (hp : p.Prime) (hp19 : 19 ≤ p) (_he : 1 ≤ e)
    (hdef_w : sigma 1 w < 2 * w) (hcop : Nat.Coprime w (p ^ e)) :
    9 * (sigma 1 (w * p ^ e) - 2 * (w * p ^ e)) < w * p ^ e := by
  have hsig : sigma 1 (w * p ^ e) = sigma 1 w * powSum p e := by
    rw [sigma_mul_coprime hcop, powSum_eq_sigma hp]
  have hps := powSum_mul_sub_one hp.one_lt e
  have hlt : powSum p e * (p - 1) < p ^ (e + 1) := by omega
  have h1 : sigma 1 (w * p ^ e) * (p - 1) < 2 * (w * p ^ e) * p := by
    rw [hsig, mul_assoc]
    calc sigma 1 w * (powSum p e * (p - 1))
        ≤ 2 * w * (powSum p e * (p - 1)) := Nat.mul_le_mul_right _ (le_of_lt hdef_w)
      _ < 2 * w * p ^ (e + 1) := by
          have hw_pos : 0 < 2 * w := by omega
          exact Nat.mul_lt_mul_of_pos_left hlt hw_pos
      _ = 2 * (w * p ^ e) * p := by rw [pow_succ]; ring
  set n := w * p ^ e
  set sn := sigma 1 n
  have h2 : (sn - 2 * n) * (p - 1) < 2 * n := by
    by_cases hle : 2 * n ≤ sn
    · have : sn * (p - 1) = (sn - 2 * n) * (p - 1) + 2 * n * (p - 1) := by
        rw [← add_mul, Nat.sub_add_cancel hle]
      have : 2 * n * p = 2 * n * (p - 1) + 2 * n := by
        have hp1 : p = (p - 1) + 1 := by omega
        conv_lhs => rw [hp1]
        ring
      omega
    · have : sn - 2 * n = 0 := by omega
      rw [this, zero_mul]
      have hw_pos : 0 < w := by omega
      exact Nat.mul_pos (by omega) (Nat.mul_pos hw_pos (pow_pos hp.pos e))
  have h18 : 18 * (sn - 2 * n) ≤ (sn - 2 * n) * (p - 1) := by
    rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
  omega

lemma pseudoperfect_of_excess_subset {n : ℕ} (ha : n.Abundant) {T : Finset ℕ}
    (hT : T ⊆ n.properDivisors) (hsum : T.sum id = sigma 1 n - 2 * n) : n.Pseudoperfect := by
  have hsig : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp ha
  have hn_pos : 0 < n := by
    by_contra h0; have : n = 0 := by omega
    subst this; simp at hsig
  refine ⟨hn_pos, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hsplit := Finset.sum_sdiff (f := fun d : ℕ => d) hT
  have htot := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  simp only [id_eq] at hsum
  rw [sigma_one_apply] at hsum
  omega


lemma mod4_sub_of_dvd4_odd {s w : ℕ} (h4 : 4 ∣ s) (hodd : Odd w) :
    (2 * w < s → (s - 2 * w) % 4 = 2) ∧ (s < 2 * w → (2 * w - s) % 4 = 2) := by
  obtain ⟨m, rfl⟩ := h4; obtain ⟨k, rfl⟩ := hodd; constructor <;> intro h <;> omega

lemma powSum_pos (p e : ℕ) : 0 < powSum p e := by
  cases e <;> simp [powSum]

/- ## Section 2: Unified `CovBad` bitmask+greedy certificates and lifting lemmas -/

lemma ble_false {a b : ℕ} (h : b < a) : Nat.ble a b = false := by
  rw [Bool.eq_false_iff]; intro h1; rw [Nat.ble_eq] at h1; omega

lemma blt_false {a b : ℕ} (h : b ≤ a) : Nat.blt a b = false := by
  rw [Bool.eq_false_iff]; intro h1; rw [Nat.blt_eq] at h1; omega

lemma beq_false {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  rw [Bool.eq_false_iff]; intro h1; rw [Nat.beq_eq] at h1; exact h h1

def SBad (bad : List ℕ) (U x : ℕ) : Prop := x ≤ U ∧ x ∉ bad

def CovBad (bad : List ℕ) (m U : ℕ) : Prop :=
  ∀ x, SBad bad U x → ∃ T ⊆ m.properDivisors, T.sum id = x

def CovBadSet (bad : List ℕ) (S : Finset ℕ) (U : ℕ) : Prop :=
  ∀ x, SBad bad U x → ∃ T ⊆ S, T.sum id = x

def subsetMask : List ℕ → ℕ
  | [] => 1
  | d :: ds =>
    let m := subsetMask ds
    m ||| (m <<< d)

lemma subsetMask_sound : ∀ (l : List ℕ) (x : ℕ), l.Nodup → (subsetMask l).testBit x = true →
    ∃ T ⊆ l.toFinset, T.sum id = x
  | [], x, _, h => by
    simp only [subsetMask] at h
    have hx0 : x = 0 := by
      cases x with
      | zero => rfl
      | succ k =>
        rw [Nat.testBit_succ] at h
        simp at h
    subst hx0
    exact ⟨∅, Finset.empty_subset _, rfl⟩
  | d :: ds, x, hnd, h => by
    have hnd_pair := List.nodup_cons.mp hnd
    simp only [subsetMask, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at h
    rcases h with h1 | ⟨hge, h2⟩
    · obtain ⟨T, hT, hTsum⟩ := subsetMask_sound ds x hnd_pair.2 h1
      exact ⟨T, hT.trans (by intro y hy; simp [hy]), hTsum⟩
    · obtain ⟨T, hT, hTsum⟩ := subsetMask_sound ds (x - d) hnd_pair.2 h2
      have hd_not : d ∉ T := fun hd => hnd_pair.1 (List.mem_toFinset.mp (hT hd))
      refine ⟨insert d T, ?_, ?_⟩
      · intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hyT
        · simp
        · exact List.mem_toFinset.mpr (List.mem_cons_of_mem d (List.mem_toFinset.mp (hT hyT)))
      · rw [Finset.sum_insert hd_not, hTsum]; simp only [id_eq]; omega

def isStrictInc : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => Nat.blt a b && isStrictInc (b :: rest)

lemma isStrictInc_lt_all : ∀ (a : ℕ) (l : List ℕ), isStrictInc (a :: l) = true → ∀ y ∈ l, a < y
  | _, [], _, _, hy => by simp at hy
  | a, b :: rest, h, y, hy => by
    simp only [isStrictInc, Bool.and_eq_true, Nat.blt_eq] at h
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact h.1
    · exact lt_trans h.1 (isStrictInc_lt_all b rest h.2 y hy')

lemma isStrictInc_nodup : ∀ (l : List ℕ), isStrictInc l = true → l.Nodup
  | [], _ => List.nodup_nil
  | a :: rest, h => by
    refine List.nodup_cons.mpr ⟨?_, ?_⟩
    · intro ha
      exact lt_irrefl a (isStrictInc_lt_all a rest h a ha)
    · cases rest with
      | nil => exact List.nodup_nil
      | cons b bs =>
        simp only [isStrictInc, Bool.and_eq_true] at h
        exact isStrictInc_nodup (b :: bs) h.2

def checkGreedyBad (H : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | cur, d :: ds => Nat.ble (d + H) cur && checkGreedyBad H (cur + d) ds

lemma covBadSet_insert {bad : List ℕ} {H : ℕ} {S : Finset ℕ} {cur d : ℕ}
    (hH : ∀ b ∈ bad, b ≤ H) (hcov : CovBadSet bad S cur)
    (hnd : d ∉ S) (hstep : d + H ≤ cur) :
    CovBadSet bad (insert d S) (cur + d) := by
  intro x hx
  by_cases hle : x ≤ cur
  · obtain ⟨T, hT, hTs⟩ := hcov x ⟨hle, hx.2⟩
    exact ⟨T, hT.trans (Finset.subset_insert d S), hTs⟩
  · have hxd : SBad bad cur (x - d) := by
      refine ⟨by have := hx.1; omega, ?_⟩
      intro hmem
      have := hH (x - d) hmem
      omega
    obtain ⟨T, hT, hTs⟩ := hcov (x - d) hxd
    have hdT : d ∉ T := fun h => hnd (hT h)
    refine ⟨insert d T, Finset.insert_subset_insert d hT, ?_⟩
    rw [Finset.sum_insert hdT, hTs]; simp only [id_eq]; omega

lemma checkGreedyBad_sound {bad : List ℕ} {H : ℕ} (hH : ∀ b ∈ bad, b ≤ H) :
    ∀ (tail : List ℕ) (S : Finset ℕ) (cur : ℕ),
    CovBadSet bad S cur → tail.Nodup → (∀ d ∈ tail, d ∉ S) →
    checkGreedyBad H cur tail = true →
    CovBadSet bad (S ∪ tail.toFinset) (cur + tail.sum)
  | [], S, cur, hcov, _, _, _ => by simpa using hcov
  | d :: ds, S, cur, hcov, hnd, hdisj, hchk => by
    simp only [checkGreedyBad, Bool.and_eq_true, Nat.ble_eq] at hchk
    obtain ⟨hstep, hrest⟩ := hchk
    have hnd_p := List.nodup_cons.mp hnd
    have hcov1 := covBadSet_insert hH hcov (hdisj d (List.mem_cons_self ..)) hstep
    have hdisj1 : ∀ y ∈ ds, y ∉ insert d S := by
      intro y hy hyi
      rcases Finset.mem_insert.mp hyi with rfl | hyS
      · exact hnd_p.1 hy
      · exact hdisj y (List.mem_cons_of_mem d hy) hyS
    have h2 := checkGreedyBad_sound hH ds (insert d S) (cur + d) hcov1 hnd_p.2 hdisj1 hrest
    have hunion : insert d S ∪ ds.toFinset = S ∪ (d :: ds).toFinset := by ext y; simp
    have hsum : cur + d + ds.sum = cur + (d :: ds).sum := by simp [List.sum_cons]; omega
    rw [hunion, hsum] at h2
    exact h2

def checkCovBad (bad : List ℕ) (H m hi : ℕ) (pref tail : List ℕ) : Bool :=
  let all := pref ++ tail
  bad.all (fun b => Nat.ble b H) &&
  isStrictInc all &&
  all.all (fun d => Nat.beq (m % d) 0 && Nat.blt d m) &&
  let mask := subsetMask pref
  (List.range (hi + 1)).all (fun x => bad.elem x || mask.testBit x) &&
  checkGreedyBad H hi tail

lemma covBad_of_check {bad : List ℕ} {H m hi : ℕ} {pref tail : List ℕ}
    (h : checkCovBad bad H m hi pref tail = true) : CovBad bad m (hi + tail.sum) := by
  simp only [checkCovBad, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Nat.beq_eq, Nat.blt_eq, Nat.ble_eq, List.elem_eq_mem, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hH, hinc⟩, hdiv⟩, hmask, hgreedy⟩ := h
  have hnd_all : (pref ++ tail).Nodup := isStrictInc_nodup _ hinc
  have hnd_p := List.nodup_append.mp hnd_all
  have hcov_pref : CovBadSet bad pref.toFinset hi := by
    intro x hx
    have hxm := hmask x (by have := hx.1; omega)
    have hbit : (subsetMask pref).testBit x = true := by
      rcases hxm with hmem | hb
      · exact absurd hmem hx.2
      · exact hb
    exact subsetMask_sound pref x hnd_p.1 hbit
  have hdisj : ∀ d ∈ tail, d ∉ pref.toFinset := by
    intro d hd hdp
    exact hnd_p.2.2 d (List.mem_toFinset.mp hdp) d hd rfl
  have hcov_all := checkGreedyBad_sound hH tail pref.toFinset hi hcov_pref hnd_p.2.1 hdisj hgreedy
  intro x hx
  obtain ⟨T, hT, hTs⟩ := hcov_all x hx
  refine ⟨T, hT.trans ?_, hTs⟩
  intro d hd
  have hmem : d ∈ pref ++ tail := by
    simp only [Finset.mem_union, List.mem_toFinset] at hd
    exact List.mem_append.mpr hd
  obtain ⟨hmod, hlt⟩ := hdiv d hmem
  exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero hmod, hlt⟩

def checkModCover (m p MB : ℕ) (bf : List ℕ) : Bool :=
  isStrictInc bf &&
  bf.all (fun d => Nat.beq (m % d) 0 && !(Nat.beq (d % p) 0)) &&
  let mask := subsetMask bf
  (List.range p).all (fun r =>
    (List.range (MB + 1)).any (fun x => Nat.beq (x % p) r && mask.testBit x))

lemma checkModCover_sound {m p MB : ℕ} {bf : List ℕ}
    (h : checkModCover m p MB bf = true) :
    (∀ b ∈ bf.toFinset, b ∣ m ∧ ¬ p ∣ b) ∧
    (∀ r < p, ∃ T ⊆ bf.toFinset, T.sum id % p = r ∧ T.sum id ≤ MB) := by
  simp only [checkModCover, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_range,
    Bool.not_eq_true', Nat.beq_eq] at h
  obtain ⟨⟨hinc, hdiv⟩, hcov⟩ := h
  have hnd : bf.Nodup := isStrictInc_nodup bf hinc
  refine ⟨?_, ?_⟩
  · intro b hb
    obtain ⟨hmod, hnot⟩ := hdiv b (List.mem_toFinset.mp hb)
    refine ⟨Nat.dvd_of_mod_eq_zero hmod, ?_⟩
    intro hpb
    have h0 : b % p = 0 := Nat.mod_eq_zero_of_dvd hpb
    rw [h0] at hnot
    exact absurd hnot (by decide)
  · intro r hr
    obtain ⟨x, hxlt, hxr, hbit⟩ := hcov r hr
    obtain ⟨T, hT, hTs⟩ := subsetMask_sound bf x hnd hbit
    exact ⟨T, hT, by rw [hTs]; exact hxr, by omega⟩

lemma modCover_mul_right {m p MB : ℕ} {BF : Finset ℕ}
    (h : (∀ b ∈ BF, b ∣ m ∧ ¬ p ∣ b) ∧
      (∀ r < p, ∃ T ⊆ BF, T.sum id % p = r ∧ T.sum id ≤ MB)) (k : ℕ) :
    (∀ b ∈ BF, b ∣ m * k ∧ ¬ p ∣ b) ∧
    (∀ r < p, ∃ T ⊆ BF, T.sum id % p = r ∧ T.sum id ≤ MB) :=
  ⟨fun b hb => ⟨dvd_mul_of_dvd_left (h.1 b hb).1 k, (h.1 b hb).2⟩, h.2⟩

def checkBadProps (bad : List ℕ) (H step : ℕ) : Bool :=
  bad.all (fun b => Nat.ble b H) &&
  (List.range (H + 1)).all (fun a =>
    Nat.blt a step || (List.range (step + 1)).any (fun d => !(bad.elem (a - d))))

lemma checkBadProps_sound {bad : List ℕ} {H step : ℕ}
    (h : checkBadProps bad H step = true) :
    (∀ b ∈ bad, b ≤ H) ∧ (∀ a, step ≤ a → ∃ d ≤ step, (a - d) ∉ bad) := by
  simp only [checkBadProps, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true', Nat.ble_eq, Nat.blt_eq, List.elem_eq_mem,
    decide_eq_false_iff_not] at h
  refine ⟨h.1, ?_⟩
  intro a ha
  by_cases hle : a ≤ H
  · rcases h.2 a (by omega) with hlt | ⟨d, hdlt, hnot⟩
    · omega
    · exact ⟨d, by omega, hnot⟩
  · refine ⟨0, Nat.zero_le step, ?_⟩
    intro hmem
    have := h.1 (a - 0) hmem
    omega

/- ### Lifting lemmas for `CovBad` -/

lemma sum_image_mul_right {T : Finset ℕ} {q : ℕ} (hq : 0 < q) :
    (T.image (· * q)).sum id = T.sum id * q := by
  rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_right hq h)]
  simp only [id_eq, Finset.sum_mul]

lemma properDivisors_subset_mul {m k : ℕ} (_hm : 0 < m) (hk : 1 ≤ k) :
    m.properDivisors ⊆ (m * k).properDivisors := by
  intro d hd
  obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp hd
  exact Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left hdvd k,
    lt_of_lt_of_le hlt (Nat.le_mul_of_pos_right m hk)⟩

lemma properDivisors_image_mul {m k : ℕ} (hk : 0 < k) {T : Finset ℕ}
    (hT : T ⊆ m.properDivisors) :
    T.image (· * k) ⊆ (m * k).properDivisors := by
  intro x hx
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp (hT hd)
  exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_right hdvd k, Nat.mul_lt_mul_of_pos_right hlt hk⟩

lemma disjoint_image_mul_of_not_dvd {A B : Finset ℕ} {p : ℕ} (hA : ∀ a ∈ A, ¬ p ∣ a) :
    Disjoint A (B.image (· * p)) := by
  rw [Finset.disjoint_left]
  intro a ha hb
  obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hb
  exact hA (b * p) ha (dvd_mul_left p b)

lemma covBad_lift_same_prime_step {bad : List ℕ} {H m p U MB : ℕ} {BF : Finset ℕ}
    (hp : p.Prime) (hm : 0 < m) (hcov : CovBad bad m U) (hH : ∀ b ∈ bad, b ≤ H)
    (hBF : ∀ b ∈ BF, b ∣ m ∧ ¬ p ∣ b)
    (hmod : ∀ r < p, ∃ T ⊆ BF, T.sum id % p = r ∧ T.sum id ≤ MB)
    (hbound : p * (H + 1) + MB ≤ U + 1) :
    CovBad bad (m * p) (p * U) := by
  intro x hx
  by_cases hle : x ≤ U
  · obtain ⟨T, hT, hTs⟩ := hcov x ⟨hle, hx.2⟩
    exact ⟨T, hT.trans (properDivisors_subset_mul hm hp.pos), hTs⟩
  · obtain ⟨T1, hT1, hmod1, hle1⟩ := hmod (x % p) (Nat.mod_lt x hp.pos)
    set b := T1.sum id
    have hb_le_x : b ≤ x := by omega
    have hdvd : p ∣ (x - b) := by
      have h1 : x = p * (x / p) + x % p := (Nat.div_add_mod x p).symm
      have h2 : b = p * (b / p) + b % p := (Nat.div_add_mod b p).symm
      have h3 : x - b = p * (x / p - b / p) := by
        have : b / p ≤ x / p := Nat.div_le_div_right hb_le_x
        rw [Nat.mul_sub_left_distrib]; omega
      exact ⟨x / p - b / p, h3⟩
    set a := (x - b) / p
    have hap : a * p = x - b := by
      obtain ⟨k, hk⟩ := hdvd
      have hk_eq : a = k := by dsimp [a]; rw [hk, Nat.mul_div_right k hp.pos]
      rw [hk_eq, mul_comm]; exact hk.symm
    have ha_lo : H + 1 ≤ a := by
      have : p * (H + 1) ≤ p * a := by rw [mul_comm p a]; omega
      exact Nat.le_of_mul_le_mul_left this hp.pos
    have ha_hi : a ≤ U := by
      have : a * p ≤ U * p := by have hx1 := hx.1; rw [mul_comm] at hx1; omega
      exact Nat.le_of_mul_le_mul_right this hp.pos
    have ha_not : a ∉ bad := fun hm => by have := hH a hm; omega
    obtain ⟨T2, hT2, hTs2⟩ := hcov a ⟨ha_hi, ha_not⟩
    have hdisj : Disjoint T1 (T2.image (· * p)) :=
      disjoint_image_mul_of_not_dvd (fun d hd => (hBF d (hT1 hd)).2)
    have hT1_sub : T1 ⊆ (m * p).properDivisors := by
      intro d hd
      have hdm := (hBF d (hT1 hd)).1
      have hle_m : d ≤ m := Nat.le_of_dvd hm hdm
      have hp2 : 2 ≤ p := hp.two_le
      exact Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left hdm p, by nlinarith⟩
    refine ⟨T1 ∪ T2.image (· * p),
      Finset.union_subset hT1_sub (properDivisors_image_mul hp.pos hT2), ?_⟩
    rw [Finset.sum_union hdisj, sum_image_mul_right hp.pos, hTs2]
    change b + a * p = x
    omega

lemma covBad_lift_same_prime_pow {bad : List ℕ} {H m p U MB : ℕ} {BF : Finset ℕ}
    (hp : p.Prime) (hm : 0 < m) (hcov : CovBad bad m U) (hH : ∀ b ∈ bad, b ≤ H)
    (hBF : ∀ b ∈ BF, b ∣ m ∧ ¬ p ∣ b)
    (hmod : ∀ r < p, ∃ T ⊆ BF, T.sum id % p = r ∧ T.sum id ≤ MB)
    (hbound : p * (H + 1) + MB ≤ U + 1) :
    ∀ k, CovBad bad (m * p ^ k) (p ^ k * U)
  | 0 => by simpa using hcov
  | k + 1 => by
    have ih := covBad_lift_same_prime_pow hp hm hcov hH hBF hmod hbound k
    have hmk : 0 < m * p ^ k := Nat.mul_pos hm (pow_pos hp.pos k)
    have hBFk : ∀ b ∈ BF, b ∣ m * p ^ k ∧ ¬ p ∣ b := fun b hb =>
      ⟨dvd_mul_of_dvd_left (hBF b hb).1 _, (hBF b hb).2⟩
    have hUk : U ≤ p ^ k * U := Nat.le_mul_of_pos_left U (pow_pos hp.pos k)
    have hstep := covBad_lift_same_prime_step hp hmk ih hH hBFk hmod (by omega)
    have hm_eq : m * p ^ k * p = m * p ^ (k + 1) := by rw [pow_succ]; ring
    have hU_eq : p * (p ^ k * U) = p ^ (k + 1) * U := by rw [pow_succ]; ring
    rw [hm_eq, hU_eq] at hstep
    exact hstep

lemma covBad_lift_same_prime_pow_of_check {bad : List ℕ} {H m p U MB : ℕ} {bf : List ℕ}
    (hp : p.Prime) (hm : 0 < m) (hcov : CovBad bad m U) (hH : ∀ b ∈ bad, b ≤ H)
    (hpair : (∀ b ∈ bf.toFinset, b ∣ m ∧ ¬ p ∣ b) ∧
      (∀ r < p, ∃ T ⊆ bf.toFinset, T.sum id % p = r ∧ T.sum id ≤ MB))
    (hbound : p * (H + 1) + MB ≤ U + 1) (k : ℕ) :
    CovBad bad (m * p ^ k) (p ^ k * U) :=
  covBad_lift_same_prime_pow hp hm hcov hH hpair.1 hpair.2 hbound k

lemma covBad_lift_same_prime_pow_of_chk {bad : List ℕ} {H m p U MB : ℕ} {bf : List ℕ}
    (hp : p.Prime) (hm : 0 < m) (hcov : CovBad bad m U) (hH : ∀ b ∈ bad, b ≤ H)
    (hchk : checkModCover m p MB bf = true) (hbound : p * (H + 1) + MB ≤ U + 1) (k : ℕ) :
    CovBad bad (m * p ^ k) (p ^ k * U) :=
  covBad_lift_same_prime_pow_of_check hp hm hcov hH (checkModCover_sound hchk) hbound k

lemma covBad_lift_new_prime_pow {bad : List ℕ} {H step m q U : ℕ}
    (hq : q.Prime) (hm : 0 < m) (hcop : Nat.Coprime m q)
    (hcov : CovBad bad m U)
    (hH : ∀ b ∈ bad, b ≤ H)
    (hrun : ∀ a, step ≤ a → ∃ d ≤ step, (a - d) ∉ bad)
    (hstep : (step + 1) * q + H ≤ U) :
    ∀ k, CovBad bad (m * q ^ k) (q ^ k * U)
  | 0 => by simpa using hcov
  | k + 1 => by
    have ih := covBad_lift_new_prime_pow hq hm hcop hcov hH hrun hstep k
    intro x hx
    by_cases hle : x ≤ U
    · obtain ⟨T, hT, hTs⟩ := hcov x ⟨hle, hx.2⟩
      exact ⟨T, hT.trans (properDivisors_subset_mul hm (pow_pos hq.pos (k + 1))), hTs⟩
    · have hq_pos : 0 < q := hq.pos
      have hx_hi : x ≤ q * (q ^ k * U) := by
        have h1 := hx.1; rw [pow_succ] at h1
        linarith only [h1, show q ^ k * q * U = q * (q ^ k * U) by ring]
      set a0 := (x - (H + 1)) / q
      have hdiv : a0 * q + (x - (H + 1)) % q = x - (H + 1) := by
        rw [mul_comm]; exact Nat.div_add_mod (x - (H + 1)) q
      have hmod := Nat.mod_lt (x - (H + 1)) hq_pos
      have ha0_ge : step + 1 ≤ a0 := by
        refine (Nat.le_div_iff_mul_le hq_pos).mpr ?_
        have : (step + 1) * q = step * q + q := by ring
        omega
      have ha0_le : a0 ≤ q ^ k * U := by
        have : a0 * q ≤ q * (q ^ k * U) := by omega
        rw [mul_comm] at this
        exact Nat.le_of_mul_le_mul_left this hq_pos
      obtain ⟨d, hd_le, ha_not⟩ := hrun a0 (by omega)
      set a := a0 - d
      have ha_le : a ≤ q ^ k * U := by omega
      have haq_le : a * q ≤ a0 * q := Nat.mul_le_mul_right q (by omega)
      set r := x - a * q
      have hr_lo : H + 1 ≤ r := by omega
      have hr_hi : r ≤ U := by
        have hdq : d * q ≤ step * q := Nat.mul_le_mul_right q hd_le
        have hdiff : a * q + d * q = a0 * q := by
          dsimp [a]; rw [← add_mul, Nat.sub_add_cancel (by omega)]
        have : (step + 1) * q = step * q + q := by ring
        omega
      have hr_not : r ∉ bad := fun hm => by have := hH r hm; omega
      obtain ⟨T1, hT1, hTs1⟩ := hcov r ⟨hr_hi, hr_not⟩
      obtain ⟨T2, hT2, hTs2⟩ := ih a ⟨ha_le, ha_not⟩
      have hdisj : Disjoint T1 (T2.image (· * q)) := by
        apply disjoint_image_mul_of_not_dvd
        intro y hy hqy
        have hym := (Nat.mem_properDivisors.mp (hT1 hy)).1
        have hq_m : q ∣ m := dvd_trans hqy hym
        have h1 : q ∣ Nat.gcd m q := Nat.dvd_gcd hq_m dvd_rfl
        rw [hcop.gcd_eq_one] at h1
        exact hq.not_dvd_one h1
      have hT1_sub : T1 ⊆ (m * q ^ (k + 1)).properDivisors :=
        hT1.trans (properDivisors_subset_mul hm (pow_pos hq.pos (k + 1)))
      have hT2_sub : T2.image (· * q) ⊆ (m * q ^ (k + 1)).properDivisors := by
        have h := properDivisors_image_mul hq_pos hT2
        have hmeq : m * q ^ k * q = m * q ^ (k + 1) := by rw [pow_succ]; ring
        rw [hmeq] at h; exact h
      refine ⟨T1 ∪ T2.image (· * q), Finset.union_subset hT1_sub hT2_sub, ?_⟩
      rw [Finset.sum_union hdisj, sum_image_mul_right hq_pos, hTs1, hTs2]
      dsimp [r]; omega

/- ## Section 2: Single `CovBad` base `675 = 3^3 * 5^2` and core helpers -/

def LIM5 : ℕ := 51 * 10 ^ 9

lemma powSum_ge_one (p e : ℕ) : 1 ≤ powSum p e := powSum_pos p e

lemma powSum_mono_right {p a b : ℕ} (hp : 1 ≤ p) (h : a ≤ b) : powSum p a ≤ powSum p b := by
  obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
  clear h
  induction d with
  | zero => exact le_rfl
  | succ k ih =>
    rw [show a + (k + 1) = (a + k) + 1 by omega, powSum]
    exact le_trans ih (le_trans (Nat.le_mul_of_pos_right _ hp) (Nat.le_succ _))

lemma powSum_odd_mod2 {p : ℕ} (hp : p % 2 = 1) : ∀ e, powSum p e % 2 = (e + 1) % 2
  | 0 => by simp [powSum]
  | k + 1 => by
    have ih := powSum_odd_mod2 hp k
    rw [powSum, Nat.add_mod, Nat.mul_mod, ih, hp]
    omega

lemma powSum_step2 (p e : ℕ) : powSum p (e + 2) = powSum p e * (p * p) + p + 1 := by
  rw [powSum, powSum]; ring

lemma div_add_one_eq_of_bounds {s d p : ℕ} (hd : 0 < d) (hlo : s < d * p) (hhi : d * p < s + d) :
    p = s / d + 1 := by
  have hdiv := Nat.div_add_mod s d
  have hmod := Nat.mod_lt s hd
  have h1 : s / d < p := by
    by_contra hle
    have := Nat.mul_le_mul_left d (show p ≤ s / d by omega)
    omega
  have h2 : p < s / d + 2 := by
    by_contra hge
    have := Nat.mul_le_mul_left d (show s / d + 2 ≤ p by omega)
    have hex : d * (s / d + 2) = d * (s / d) + 2 * d := by ring
    omega
  omega

lemma div_add_one_le_of_lt {s d p : ℕ} (hd : 0 < d) (hlo : s < d * p) : s / d + 1 ≤ p := by
  have hdiv := Nat.div_add_mod s d
  have hmod := Nat.mod_lt s hd
  by_contra hlt
  have := Nat.mul_le_mul_left d (show p ≤ s / d by omega)
  omega

lemma le_div_add_one_of_mul_lt {M d p : ℕ} (hd : 0 < d) (hlt : d * (p - 1) < M) : p ≤ M / d + 1 := by
  have hdiv := Nat.div_add_mod M d
  have hmod := Nat.mod_lt M hd
  by_contra hgt
  have := Nat.mul_le_mul_left d (show M / d + 1 ≤ p - 1 by omega)
  have hex : d * (M / d + 1) = d * (M / d) + d := by ring
  omega

lemma unique_q_eq {w d q : ℕ} (hd : 0 < d) (h1 : d * q < 2 * w) (h2 : 2 * w < d * (q + 1)) :
    (2 * w) % d ≠ 0 ∧ q = 2 * w / d := by
  have hdiv := Nat.div_add_mod (2 * w) d
  have hmod := Nat.mod_lt (2 * w) hd
  refine ⟨?_, ?_⟩
  · intro h0
    rw [h0, add_zero] at hdiv
    have ha : q < 2 * w / d := by
      by_contra hle; have := Nat.mul_le_mul_left d (show 2 * w / d ≤ q by omega); omega
    have hb : 2 * w / d < q + 1 := by
      by_contra hge; have := Nat.mul_le_mul_left d (show q + 1 ≤ 2 * w / d by omega); omega
    omega
  · have ha : q ≤ 2 * w / d := by
      by_contra hlt
      have := Nat.mul_le_mul_left d (show 2 * w / d + 1 ≤ q by omega)
      have hex : d * (2 * w / d + 1) = d * (2 * w / d) + d := by ring
      omega
    have hb : 2 * w / d < q + 1 := by
      by_contra hge; have := Nat.mul_le_mul_left d (show q + 1 ≤ 2 * w / d by omega); omega
    omega

lemma next_def_ge_of_d_mul_ge {w sw p e M : ℕ} (hp : 1 < p) (hdef_w : sw < 2 * w)
    (hdef : sw * powSum p e < 2 * (w * p ^ e))
    (hge : 2 * w ≤ (2 * w - sw) * p) (hM : M * (p - 1) < sw) :
    M ≤ 2 * (w * p ^ e) - sw * powSum p e := by
  set d := 2 * w - sw
  have hw : 2 * w = sw + d := by omega
  have hps := powSum_mul_sub_one hp e
  have hpow : p ^ (e + 1) = p ^ e * p := pow_succ p e
  have hex : (2 * (w * p ^ e) - sw * powSum p e) * (p - 1) +
      sw * (powSum p e * (p - 1)) = 2 * w * p ^ e * (p - 1) := by
    rw [Nat.sub_mul]
    have hle : sw * powSum p e * (p - 1) ≤ 2 * (w * p ^ e) * (p - 1) :=
      Nat.mul_le_mul_right _ (le_of_lt hdef)
    have h1 : sw * (powSum p e * (p - 1)) = sw * powSum p e * (p - 1) := by ring
    have h2 : 2 * (w * p ^ e) * (p - 1) = 2 * w * p ^ e * (p - 1) := by ring
    rw [h1, ← h2, Nat.sub_add_cancel hle]
  have h3 : 2 * w * p ^ e * (p - 1) + 2 * w * p ^ e = 2 * w * p ^ e * p := by
    have hp1 : (p - 1) + 1 = p := by omega
    calc 2 * w * p ^ e * (p - 1) + 2 * w * p ^ e
        = 2 * w * p ^ e * ((p - 1) + 1) := by ring
      _ = 2 * w * p ^ e * p := by rw [hp1]
  have h4 : sw * (powSum p e * (p - 1)) + sw = sw * (p ^ e * p) := by
    calc sw * (powSum p e * (p - 1)) + sw
        = sw * (powSum p e * (p - 1) + 1) := by ring
      _ = sw * p ^ (e + 1) := by rw [hps]
      _ = sw * (p ^ e * p) := by rw [hpow]
  have h5 : 2 * w * p ^ e * p = sw * (p ^ e * p) + (d * p) * p ^ e := by
    have : 2 * w * p ^ e * p = (sw + d) * p ^ e * p := by rw [← hw]
    rw [this]; ring
  have h6 : 2 * w * p ^ e ≤ (d * p) * p ^ e := Nat.mul_le_mul_right _ hge
  have h7 : sw ≤ (2 * (w * p ^ e) - sw * powSum p e) * (p - 1) := by omega
  by_contra hlt
  have h8 : (2 * (w * p ^ e) - sw * powSum p e) * (p - 1) ≤ M * (p - 1) :=
    Nat.mul_le_mul_right _ (by omega)
  omega

lemma prime_not_dvd_small {p : ℕ} (hp : p.Prime) (h7 : 7 < p) :
    p % 2 ≠ 0 ∧ p % 3 ≠ 0 ∧ p % 5 ≠ 0 ∧ p % 7 ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h; have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 2) hp).mp (Nat.dvd_of_mod_eq_zero h); omega
  · intro h; have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h); omega
  · intro h; have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five hp).mp (Nat.dvd_of_mod_eq_zero h); omega
  · intro h; have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 7) hp).mp (Nat.dvd_of_mod_eq_zero h); omega


def MOD210_COP_1 : List ℕ :=
  [1, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103]

def MOD210_COP_2 : List ℕ :=
  [107, 109, 113, 121, 127, 131, 137, 139, 143, 149, 151, 157, 163, 167, 169, 173, 179, 181, 187, 191,
   193, 197, 199, 209]

def MOD210_COP : List ℕ := MOD210_COP_1 ++ MOD210_COP_2

lemma mod210_cop_mem {r : ℕ} (hr : r < 210)
    (h2 : r % 2 ≠ 0) (h3 : r % 3 ≠ 0) (h5 : r % 5 ≠ 0) (h7 : r % 7 ≠ 0) :
    r ∈ MOD210_COP := by
  have hchk : (List.range 210).all (fun k =>
      if k % 2 != 0 && k % 3 != 0 && k % 5 != 0 && k % 7 != 0 then k ∈ MOD210_COP else true) = true := by
    decide +kernel
  have h := List.all_eq_true.mp hchk r (List.mem_range.mpr hr)
  have h2' : r % 2 = 1 := by omega
  have hc : (r % 2 != 0 && r % 3 != 0 && r % 5 != 0 && r % 7 != 0) = true := by
    simp [h2', h3, h5, h7]
  rw [hc] at h
  simpa using h

lemma mod210_cop_of_prime {p : ℕ} (hp : p.Prime) (h7 : 7 < p) : p % 210 ∈ MOD210_COP := by
  have hns := prime_not_dvd_small hp h7
  exact mod210_cop_mem (Nat.mod_lt p (by decide))
    (by have := hns.1; omega) (by have := hns.2.1; omega)
    (by have := hns.2.2.1; omega) (by have := hns.2.2.2; omega)

/- ## Section 3: `CovBad` base `3213 = 3^3 * 7 * 17` and lifting across `17^1 * 3^(e3 - 3)` -/

def BAD3213 : List ℕ := [2, 5, 6, 14, 15, 23]

lemma ok_props_bad3213 : checkBadProps BAD3213 23 2 = true := by decide
lemma bad_le_3213 : ∀ b ∈ BAD3213, b ≤ 23 := (checkBadProps_sound ok_props_bad3213).1
lemma bad_run_3213 : ∀ a, 2 ≤ a → ∃ d ≤ 2, (a - d) ∉ BAD3213 := (checkBadProps_sound ok_props_bad3213).2

lemma ok_cov_3213 :
    checkCovBad BAD3213 23 3213 112 [1, 3, 7, 9, 17, 21, 27, 51] [63, 119, 153, 189, 357, 459, 1071] = true := by
  decide +kernel

lemma ok_mod_3213_17 : checkModCover 3213 17 41 [1, 3, 7, 9, 21] = true := by decide +kernel
lemma ok_mod_54621_3 : checkModCover 54621 3 8 [1, 7] = true := by decide +kernel

lemma covBad_base_54621 : CovBad BAD3213 54621 42891 := by
  have h0 : CovBad BAD3213 3213 2523 := by
    have h := covBad_of_check ok_cov_3213
    have hu : 112 + ([63, 119, 153, 189, 357, 459, 1071] : List ℕ).sum = 2523 := by decide
    rwa [hu] at h
  have h1 := covBad_lift_same_prime_pow_of_chk (by decide : Nat.Prime 17) (by omega : 0 < 3213)
    h0 bad_le_3213 ok_mod_3213_17 (by omega : 17 * (23 + 1) + 41 ≤ 2523 + 1) 1
  rw [show 3213 * 17 ^ 1 = 54621 by norm_num, show 17 ^ 1 * 2523 = 42891 by norm_num] at h1
  exact h1

lemma covBad_lift_54621_e3 (e3 : ℕ) (he3 : 3 ≤ e3) :
    CovBad BAD3213 (3 ^ e3 * 7 * 17 ^ 2) (3 ^ (e3 - 3) * 42891) := by
  have h := covBad_lift_same_prime_pow_of_chk Nat.prime_three (by omega : 0 < 54621)
    covBad_base_54621 bad_le_3213 ok_mod_54621_3 (by omega : 3 * (23 + 1) + 8 ≤ 42891 + 1) (e3 - 3)
  have hm : 54621 * 3 ^ (e3 - 3) = 3 ^ e3 * 7 * 17 ^ 2 := by
    have hpow : 3 ^ 3 * 3 ^ (e3 - 3) = 3 ^ e3 := by rw [← pow_add, Nat.add_sub_cancel' he3]
    calc 54621 * 3 ^ (e3 - 3) = (3 ^ 3 * 3 ^ (e3 - 3)) * 7 * 17 ^ 2 := by ring
      _ = 3 ^ e3 * 7 * 17 ^ 2 := by rw [hpow]
  rwa [hm] at h

/- ## Section 4: Fast pure-`ℕ` kernel checker for `d7 ≥ 8` and `E ∉ {2, 6, 14}` (`has3`-tracked) -/

def hasSmallFactor59 (p : ℕ) : Bool :=
  Nat.beq (p % 11) 0 || Nat.beq (p % 13) 0 || Nat.beq (p % 17) 0 || Nat.beq (p % 19) 0 ||
  Nat.beq (p % 23) 0 || Nat.beq (p % 29) 0 || Nat.beq (p % 31) 0 || Nat.beq (p % 37) 0 ||
  Nat.beq (p % 41) 0 || Nat.beq (p % 43) 0 || Nat.beq (p % 47) 0 || Nat.beq (p % 53) 0 ||
  Nat.beq (p % 59) 0

def checkE8Pow (has3 : Bool) (w7 s7 q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe8, s8p =>
    if Nat.ble LIMIT (w7 * pe8) then true
    else if Nat.blt (2 * w7 * pe8) (s7 * s8p) then
      let E := s7 * s8p - 2 * w7 * pe8
      if has3 then
        Nat.beq (s8p % 3) 0 || !Nat.beq E 6
      else
        !Nat.beq E 2 && !Nat.beq E 6 && !Nat.beq E 14
    else
      checkE8Pow has3 w7 s7 q fuel (pe8 * q) (s8p * q + 1)

def checkE8One (w7 s7 p7 d7 E : ℕ) (needDiv3 : Bool) : Bool :=
  if Nat.ble s7 E || !Nat.beq ((s7 - E) % d7) 0 then true
  else
    let q := (s7 - E) / d7
    Nat.ble q p7 || Nat.ble LIMIT (w7 * q) || Nat.beq (q % 2) 0 ||
      Nat.beq (q % 3) 0 || Nat.beq (q % 5) 0 || Nat.beq (q % 7) 0 ||
      (if needDiv3 then !Nat.beq ((q + 1) % 3) 0 else Nat.beq ((q + 1) % 3) 0)

def checkW7 (has3 : Bool) (p7 w7 s7 : ℕ) : Bool :=
  if Nat.ble (2 * w7) s7 then true
  else
    let d7 := 2 * w7 - s7
    if Nat.ble d7 7 then false
    else
      let ok1 :=
        if has3 then
          checkE8One w7 s7 p7 d7 6 false
        else
          checkE8One w7 s7 p7 d7 2 false &&
          checkE8One w7 s7 p7 d7 6 true &&
          checkE8One w7 s7 p7 d7 14 false
      let ok2 :=
        if Nat.ble LIMIT (w7 * p7 * p7) || Nat.beq ((2 * w7) % d7) 0 then true
        else
          let q := (2 * w7) / d7
          if Nat.ble q p7 || Nat.ble LIMIT (w7 * q * q) then true
          else checkE8Pow has3 w7 s7 q 5 (q * q) (q * q + q + 1)
      ok1 && ok2

def checkP7Pow (has3 : Bool) (w6 s6 p7 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe7, s7p =>
    if Nat.ble LIMIT (w6 * pe7 * (p7 + 2)) then true
    else
      let d3 := Nat.beq (s7p % 3) 0
      let d9 := Nat.beq (s7p % 9) 0
      let okCur :=
        if d9 || (has3 && d3) then true
        else
          let w7 := w6 * pe7
          let s7 := s6 * s7p
          if Nat.ble (2 * w7) s7 then true else checkW7 (has3 || d3) p7 w7 s7
      okCur && checkP7Pow has3 w6 s6 p7 fuel (pe7 * p7) (s7p * p7 + 1)

def checkP7 (has3 : Bool) (w6 s6 lo7 ub7 p7 : ℕ) : Bool :=
  if Nat.blt p7 lo7 || Nat.blt ub7 p7 || Nat.ble LIMIT (w6 * p7 * (p7 + 2)) ||
     hasSmallFactor59 p7 then true
  else checkP7Pow has3 w6 s6 p7 6 p7 (p7 + 1)

def checkB7Loop (has3 : Bool) (w6 s6 lo7 ub7 : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, b7 =>
    if Nat.blt ub7 b7 || Nat.ble LIMIT (w6 * b7 * (b7 + 2)) then true
    else
      MOD210_COP.all (fun r7 => checkP7 has3 w6 s6 lo7 ub7 (b7 + r7)) &&
      checkB7Loop has3 w6 s6 lo7 ub7 fuel (b7 + 210)

def checkW6 (has3 : Bool) (w6 s6 p6 : ℕ) : Bool :=
  if Nat.ble (2 * w6) s6 then true
  else
    let d6 := 2 * w6 - s6
    let a := p6 + 2
    let b := s6 / d6 + 1
    let lo7 := if Nat.ble a b then b else a
    let ub7 := (2 * s6) / d6 + 1
    let b7_0 := (lo7 / 210) * 210
    checkB7Loop has3 w6 s6 lo7 ub7 65 b7_0

def checkP6Pow (has3 : Bool) (w5 s5 p6 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe6, s6p =>
    if Nat.ble LIMIT (w5 * pe6 * (p6 + 2) * (p6 + 4)) then true
    else
      let d3 := Nat.beq (s6p % 3) 0
      let d9 := Nat.beq (s6p % 9) 0
      let okCur :=
        if d9 || (has3 && d3) then true
        else
          let w6 := w5 * pe6
          let s6 := s5 * s6p
          if Nat.ble (2 * w6) s6 then true else checkW6 (has3 || d3) w6 s6 p6
      okCur && checkP6Pow has3 w5 s5 p6 fuel (pe6 * p6) (s6p * p6 + 1)

def checkP6 (has3 : Bool) (w5 s5 lo6 ub6 p6 : ℕ) : Bool :=
  if Nat.blt p6 lo6 || Nat.blt ub6 p6 || Nat.ble LIMIT (w5 * p6 * (p6 + 2) * (p6 + 4)) ||
     hasSmallFactor59 p6 then true
  else if Nat.ble (s5 * p6 * (p6 + 2) * (p6 + 4)) (2 * w5 * (p6 - 1) * (p6 + 1) * (p6 + 3)) then true
  else checkP6Pow has3 w5 s5 p6 6 p6 (p6 + 1)

def checkBoxB6 (has3 : Bool) (w5 s5 lo6 ub6 b6 : ℕ) (rs : List ℕ) : Bool :=
  rs.all (fun r6 => checkP6 has3 w5 s5 lo6 ub6 (b6 + r6))

/- ### Soundness lemmas -/

lemma hasSmallFactor59_false_of_prime {p : ℕ} (hp : p.Prime) (h59 : 59 < p) :
    hasSmallFactor59 p = false := by
  have hnd : ∀ q : ℕ, q.Prime → q ≤ 59 → Nat.beq (p % q) 0 = false := fun q hq hq59 =>
    beq_false (fun h0 => by
      have := (Nat.prime_dvd_prime_iff_eq hq hp).mp (Nat.dvd_of_mod_eq_zero h0)
      omega)
  simp only [hasSmallFactor59,
    hnd 11 (by decide) (by decide), hnd 13 (by decide) (by decide), hnd 17 (by decide) (by decide),
    hnd 19 (by decide) (by decide), hnd 23 (by decide) (by decide), hnd 29 (by decide) (by decide),
    hnd 31 (by decide) (by decide), hnd 37 (by decide) (by decide), hnd 41 (by decide) (by decide),
    hnd 43 (by decide) (by decide), hnd 47 (by decide) (by decide), hnd 53 (by decide) (by decide),
    hnd 59 (by decide) (by decide), Bool.or_false]

lemma beq_mod3_mul (a b : ℕ) :
    Nat.beq ((a * b) % 3) 0 = (Nat.beq (a % 3) 0 || Nat.beq (b % 3) 0) := by
  by_cases ha : a % 3 = 0 <;> by_cases hb : b % 3 = 0
  · have h : (a * b) % 3 = 0 := by rw [Nat.mul_mod, ha, hb]
    simp [ha, hb, h]
  · have h : (a * b) % 3 = 0 := by rw [Nat.mul_mod, ha]; simp
    simp [ha, h]
  · have h : (a * b) % 3 = 0 := by rw [Nat.mul_mod, hb]; simp
    simp [hb, h]
  · have h : (a * b) % 3 ≠ 0 := by
      intro h0
      have hd : 3 ∣ a * b := Nat.dvd_of_mod_eq_zero h0
      rcases Nat.prime_three.dvd_mul.mp hd with h1 | h2
      · exact ha (Nat.mod_eq_zero_of_dvd h1)
      · exact hb (Nat.mod_eq_zero_of_dvd h2)
    simp [beq_false ha, beq_false hb, beq_false h]

lemma checkW7_d7_ge8 {has3 : Bool} {p7 w7 s7 : ℕ}
    (hdef7 : s7 < 2 * w7) (hchk : checkW7 has3 p7 w7 s7 = true) :
    8 ≤ 2 * w7 - s7 := by
  simp only [checkW7] at hchk
  rw [ble_false hdef7] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  by_contra hlt
  have hle : 2 * w7 - s7 ≤ 7 := by omega
  have hble : Nat.ble (2 * w7 - s7) 7 = true := Nat.ble_eq.mpr hle
  rw [hble] at hchk; exact Bool.false_ne_true hchk

lemma checkE8Pow_sound : ∀ (fuel : ℕ) {has3 : Bool} {w7 s7 q k : ℕ},
    1 ≤ q → checkE8Pow has3 w7 s7 q fuel (q ^ k) (powSum q k) = true →
    ∀ e8, k ≤ e8 → w7 * q ^ e8 < LIMIT →
    2 * (w7 * q ^ e8) < s7 * powSum q e8 →
    (∀ j, j < e8 → s7 * powSum q j < 2 * (w7 * q ^ j)) →
    (has3 = true → powSum q e8 % 3 ≠ 0 ∧ s7 * powSum q e8 - 2 * (w7 * q ^ e8) = 6 → False) ∧
    (has3 = false →
      (s7 * powSum q e8 - 2 * (w7 * q ^ e8) = 2 ∨
       s7 * powSum q e8 - 2 * (w7 * q ^ e8) = 6 ∨
       s7 * powSum q e8 - 2 * (w7 * q ^ e8) = 14) → False)
  | 0, _, _, _, _, _, _, h, _, _, _, _, _ => by simp [checkE8Pow] at h
  | fuel + 1, has3, w7, s7, q, k, hq1, h, e8, hke, hlim, hab, hdef_prev => by
    simp only [checkE8Pow] at h
    have hlim_k : w7 * q ^ k < LIMIT :=
      lt_of_le_of_lt (Nat.mul_le_mul_left w7 (Nat.pow_le_pow_right hq1 hke)) hlim
    rw [ble_false hlim_k] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
    by_cases heq : e8 = k
    · subst heq
      have hblt : Nat.blt (2 * w7 * q ^ e8) (s7 * powSum q e8) = true := by
        rw [Nat.blt_eq, mul_assoc]; exact hab
      rw [hblt] at h; simp only [↓reduceIte] at h
      have hmul : 2 * w7 * q ^ e8 = 2 * (w7 * q ^ e8) := by ring
      rw [hmul] at h
      constructor
      · intro htrue ⟨h3, h6⟩
        rw [htrue, beq_false h3, h6] at h
        simp at h
      · intro hfalse hE
        rw [hfalse] at h
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at h
        rcases hE with h2 | h6 | h14
        · rw [h2] at h; exact Bool.false_ne_true h.1.1.symm
        · rw [h6] at h; exact Bool.false_ne_true h.1.2.symm
        · rw [h14] at h; exact Bool.false_ne_true h.2.symm
    · have hprev := hdef_prev k (by omega)
      have hblt : Nat.blt (2 * w7 * q ^ k) (s7 * powSum q k) = false := blt_false (by linarith)
      rw [hblt] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      have hnext : checkE8Pow has3 w7 s7 q fuel (q ^ (k + 1)) (powSum q (k + 1)) = true := by
        rw [pow_succ, powSum]; exact h
      exact checkE8Pow_sound fuel hq1 hnext e8 (by omega) hlim hab hdef_prev

lemma checkE8One_sound {w7 s7 p7 p8 E : ℕ} {needDiv3 : Bool}
    (hp8 : p8.Prime) (hp78 : p7 < p8) (hp8_7 : 7 < p8)
    (hE_pos : 0 < E) (hs7_E : E < s7) (hdef7 : s7 < 2 * w7) (hlim : w7 * p8 < LIMIT)
    (h3cond : if needDiv3 then (p8 + 1) % 3 = 0 else (p8 + 1) % 3 ≠ 0)
    (hchk : checkE8One w7 s7 p7 (2 * w7 - s7) E needDiv3 = true) :
    s7 * (p8 + 1) - 2 * (w7 * p8) ≠ E := by
  intro hE
  set d7 := 2 * w7 - s7
  have hd7_pos : 0 < d7 := by omega
  have hmul : d7 * p8 = s7 - E := by
    have : s7 + d7 = 2 * w7 := by omega
    have h1 : 2 * (w7 * p8) = s7 * p8 + d7 * p8 := by
      calc 2 * (w7 * p8) = (2 * w7) * p8 := by ring
        _ = (s7 + d7) * p8 := by rw [this]
        _ = s7 * p8 + d7 * p8 := by ring
    have h2 : s7 * (p8 + 1) = s7 * p8 + s7 := by ring
    omega
  have hmod : (s7 - E) % d7 = 0 := by rw [← hmul, mul_comm]; exact Nat.mul_mod_left p8 d7
  have hdiv : (s7 - E) / d7 = p8 := by rw [← hmul, Nat.mul_div_right p8 hd7_pos]
  simp only [checkE8One] at hchk
  have hc : (Nat.ble s7 E || !Nat.beq ((s7 - E) % d7) 0) = false := by
    simp [ble_false hs7_E, hmod]
  rw [hc] at hchk; simp only [Bool.false_eq_true, ↓reduceIte, hdiv] at hchk
  have hns := prime_not_dvd_small hp8 hp8_7
  have h3b : (if needDiv3 then !Nat.beq ((p8 + 1) % 3) 0 else Nat.beq ((p8 + 1) % 3) 0) = false := by
    cases needDiv3
    · simp only [Bool.false_eq_true, ↓reduceIte] at h3cond ⊢
      exact beq_false h3cond
    · simp only [↓reduceIte] at h3cond ⊢
      simp [h3cond]
  have hbad : (Nat.ble p8 p7 || Nat.ble LIMIT (w7 * p8) || Nat.beq (p8 % 2) 0 ||
      Nat.beq (p8 % 3) 0 || Nat.beq (p8 % 5) 0 || Nat.beq (p8 % 7) 0 ||
      (if needDiv3 then !Nat.beq ((p8 + 1) % 3) 0 else Nat.beq ((p8 + 1) % 3) 0)) = false := by
    simp [ble_false hp78, ble_false hlim, beq_false hns.1, beq_false hns.2.1,
      beq_false hns.2.2.1, beq_false hns.2.2.2, h3b]
  rw [hbad] at hchk; exact Bool.false_ne_true hchk

lemma checkW7_elim_sound {w7 s7 p7 p8 e8 : ℕ}
    (hp8 : p8.Prime) (hp78 : p7 < p8) (hp8_7 : 7 < p8) (he8 : 1 ≤ e8)
    (hs7_14 : 14 < s7) (hdef7 : s7 < 2 * w7) (hlim : w7 * p8 ^ e8 < LIMIT)
    (hab : 2 * (w7 * p8 ^ e8) < s7 * powSum p8 e8)
    (hdef_prev : ∀ j, j < e8 → s7 * powSum p8 j < 2 * (w7 * p8 ^ j))
    (h3_w7 : 3 ∣ w7) (hnot9_sn : ¬ 9 ∣ s7 * powSum p8 e8)
    (hchk : checkW7 (Nat.beq (s7 % 3) 0) p7 w7 s7 = true)
    (hE : s7 * powSum p8 e8 - 2 * (w7 * p8 ^ e8) = 2 ∨
          s7 * powSum p8 e8 - 2 * (w7 * p8 ^ e8) = 6 ∨
          s7 * powSum p8 e8 - 2 * (w7 * p8 ^ e8) = 14) : False := by
  have hd7_8 : 8 ≤ 2 * w7 - s7 := checkW7_d7_ge8 hdef7 hchk
  simp only [checkW7] at hchk
  rw [ble_false hdef7] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  set d7 := 2 * w7 - s7
  rw [ble_false (by omega : 7 < d7)] at hchk
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
  have hd7_pos : 0 < d7 := by omega
  by_cases he8_1 : e8 = 1
  · subst he8_1
    have hps1 : powSum p8 1 = p8 + 1 := by simp [powSum]
    rw [hps1] at hab hnot9_sn hE
    rw [pow_one] at hlim hab hE
    by_cases h3s : s7 % 3 = 0
    · have hb : Nat.beq (s7 % 3) 0 = true := by simp [h3s]
      rw [hb] at hchk; simp only [↓reduceIte] at hchk
      have h3_s7 : 3 ∣ s7 := Nat.dvd_of_mod_eq_zero h3s
      have h3_sn : 3 ∣ s7 * (p8 + 1) := dvd_mul_of_dvd_left h3_s7 _
      have h3_E : 3 ∣ s7 * (p8 + 1) - 2 * (w7 * p8) :=
        Nat.dvd_sub h3_sn (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h3_w7 p8) 2)
      have hE6 : s7 * (p8 + 1) - 2 * (w7 * p8) = 6 := by
        rcases hE with h | h | h
        · rw [h] at h3_E; exact absurd h3_E (by decide)
        · exact h
        · rw [h] at h3_E; exact absurd h3_E (by decide)
      have h3_p8 : (p8 + 1) % 3 ≠ 0 := by
        intro h0; exact hnot9_sn (mul_dvd_mul h3_s7 (Nat.dvd_of_mod_eq_zero h0))
      exact checkE8One_sound hp8 hp78 hp8_7 (by omega) (by omega) hdef7 hlim (by simpa using h3_p8) hchk.1 hE6
    · have hb : Nat.beq (s7 % 3) 0 = false := beq_false h3s
      rw [hb] at hchk; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
      have h3_2n : 3 ∣ 2 * (w7 * p8) := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h3_w7 p8) 2
      rcases hE with hE2 | hE6 | hE14
      · have h3_p8 : (p8 + 1) % 3 ≠ 0 := by
          intro h0
          have h3_sn : 3 ∣ s7 * (p8 + 1) := dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) s7
          have h3_E : 3 ∣ s7 * (p8 + 1) - 2 * (w7 * p8) := Nat.dvd_sub h3_sn h3_2n
          rw [hE2] at h3_E; exact absurd h3_E (by decide)
        exact checkE8One_sound hp8 hp78 hp8_7 (by omega) (by omega) hdef7 hlim (by simpa using h3_p8) hchk.1.1.1 hE2
      · have h3_p8 : (p8 + 1) % 3 = 0 := by
          have hsum : s7 * (p8 + 1) = 2 * (w7 * p8) + 6 := by omega
          have h3_sn : 3 ∣ s7 * (p8 + 1) := by rw [hsum]; exact dvd_add h3_2n ⟨2, by norm_num⟩
          rcases Nat.prime_three.dvd_mul.mp h3_sn with h1 | h2
          · exact absurd (Nat.mod_eq_zero_of_dvd h1) h3s
          · exact Nat.mod_eq_zero_of_dvd h2
        exact checkE8One_sound hp8 hp78 hp8_7 (by omega) (by omega) hdef7 hlim (by simpa using h3_p8) hchk.1.1.2 hE6
      · have h3_p8 : (p8 + 1) % 3 ≠ 0 := by
          intro h0
          have h3_sn : 3 ∣ s7 * (p8 + 1) := dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) s7
          have h3_E : 3 ∣ s7 * (p8 + 1) - 2 * (w7 * p8) := Nat.dvd_sub h3_sn h3_2n
          rw [hE14] at h3_E; exact absurd h3_E (by decide)
        exact checkE8One_sound hp8 hp78 hp8_7 (by omega) (by omega) hdef7 hlim (by simpa using h3_p8) hchk.1.2 hE14
  · have he8_2 : 2 ≤ e8 := by omega
    have huq : d7 * p8 < 2 * w7 ∧ 2 * w7 < d7 * (p8 + 1) :=
      unique_q_bounds hp8 he8_2 hdef7 hab (hdef_prev (e8 - 1) (by omega))
    obtain ⟨hmod_ne, hp8_eq⟩ := unique_q_eq hd7_pos huq.1 huq.2
    have hlim2 : w7 * p8 * p8 < LIMIT := by
      have h1 : p8 * p8 ≤ p8 ^ e8 := by rw [← pow_two]; exact Nat.pow_le_pow_right hp8.pos he8_2
      have h2 := Nat.mul_le_mul_left w7 h1
      linarith only [h2, hlim, show w7 * p8 * p8 = w7 * (p8 * p8) by ring]
    have hlim_p7 : w7 * p7 * p7 < LIMIT := by
      have h1 : p7 * p7 ≤ p8 * p8 := Nat.mul_le_mul (le_of_lt hp78) (le_of_lt hp78)
      have h2 := Nat.mul_le_mul_left w7 h1
      linarith only [h2, hlim2, show w7 * p7 * p7 = w7 * (p7 * p7) by ring, show w7 * p8 * p8 = w7 * (p8 * p8) by ring]
    have h2 := hchk.2
    have hf1 : (Nat.ble LIMIT (w7 * p7 * p7) || Nat.beq ((2 * w7) % d7) 0) = false := by
      simp [ble_false hlim_p7, beq_false hmod_ne]
    rw [hf1] at h2; simp only [Bool.false_eq_true, ↓reduceIte] at h2
    rw [← hp8_eq] at h2
    have hf2 : (Nat.ble p8 p7 || Nat.ble LIMIT (w7 * p8 * p8)) = false := by
      simp [ble_false hp78, ble_false hlim2]
    rw [hf2] at h2; simp only [Bool.false_eq_true, ↓reduceIte] at h2
    have hstart : checkE8Pow (Nat.beq (s7 % 3) 0) w7 s7 p8 5 (p8 ^ 2) (powSum p8 2) = true := by
      have ha : p8 ^ 2 = p8 * p8 := by ring
      have hb : powSum p8 2 = p8 * p8 + p8 + 1 := by simp [powSum]; ring
      rw [ha, hb]; exact h2
    have hres := checkE8Pow_sound 5 hp8.pos hstart e8 he8_2 hlim hab hdef_prev
    by_cases h3s : s7 % 3 = 0
    · have hb : Nat.beq (s7 % 3) 0 = true := by simp [h3s]
      have h3_s7 : 3 ∣ s7 := Nat.dvd_of_mod_eq_zero h3s
      have h3_sn : 3 ∣ s7 * powSum p8 e8 := dvd_mul_of_dvd_left h3_s7 _
      have h3_E : 3 ∣ s7 * powSum p8 e8 - 2 * (w7 * p8 ^ e8) :=
        Nat.dvd_sub h3_sn (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h3_w7 _) 2)
      have hE6 : s7 * powSum p8 e8 - 2 * (w7 * p8 ^ e8) = 6 := by
        rcases hE with h | h | h
        · rw [h] at h3_E; exact absurd h3_E (by decide)
        · exact h
        · rw [h] at h3_E; exact absurd h3_E (by decide)
      have h3_p8 : powSum p8 e8 % 3 ≠ 0 := by
        intro h0; exact hnot9_sn (mul_dvd_mul h3_s7 (Nat.dvd_of_mod_eq_zero h0))
      exact hres.1 hb ⟨h3_p8, hE6⟩
    · exact hres.2 (beq_false h3s) hE

lemma checkP7Pow_sound : ∀ (fuel : ℕ) {has3 : Bool} {w6 s6 p7 k : ℕ},
    1 ≤ p7 → has3 = Nat.beq (s6 % 3) 0 →
    checkP7Pow has3 w6 s6 p7 fuel (p7 ^ k) (powSum p7 k) = true →
    ∀ e7, k ≤ e7 → w6 * p7 ^ e7 * (p7 + 2) < LIMIT →
    s6 * powSum p7 e7 < 2 * (w6 * p7 ^ e7) →
    ¬ 9 ∣ s6 * powSum p7 e7 →
    checkW7 (Nat.beq ((s6 * powSum p7 e7) % 3) 0) p7 (w6 * p7 ^ e7) (s6 * powSum p7 e7) = true
  | 0, _, _, _, _, _, _, _, h, _, _, _, _, _ => by simp [checkP7Pow] at h
  | fuel + 1, has3, w6, s6, p7, k, hp7, hh3, h, e7, hke, hlim, hdef, hnot9 => by
    simp only [checkP7Pow] at h
    have hlim_k : w6 * p7 ^ k * (p7 + 2) < LIMIT :=
      lt_of_le_of_lt (Nat.mul_le_mul_right (p7 + 2) (Nat.mul_le_mul_left w6 (Nat.pow_le_pow_right hp7 hke))) hlim
    rw [ble_false hlim_k] at h; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
    by_cases heq : e7 = k
    · subst heq
      have h1 := h.1
      have hnot_kill : ¬ (Nat.beq (powSum p7 e7 % 9) 0 || (has3 && Nat.beq (powSum p7 e7 % 3) 0)) = true := by
        intro hc
        rcases Bool.or_eq_true_iff.mp hc with h9 | h33
        · exact hnot9 (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp h9)) _)
        · rcases Bool.and_eq_true_iff.mp h33 with ⟨hc1, hc2⟩
          exact hnot9 (mul_dvd_mul (Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp (hh3 ▸ hc1)))
            (Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp hc2)))
      rw [if_neg hnot_kill] at h1
      rw [ble_false hdef] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
      rw [beq_mod3_mul, ← hh3]; exact h1
    · have hnext : checkP7Pow has3 w6 s6 p7 fuel (p7 ^ (k + 1)) (powSum p7 (k + 1)) = true := by
        rw [pow_succ, powSum]; exact h.2
      exact checkP7Pow_sound fuel hp7 hh3 hnext e7 (by omega) hlim hdef hnot9

lemma checkB7Loop_sound : ∀ (fuel : ℕ) {has3 : Bool} {w6 s6 lo7 ub7 b7 : ℕ},
    b7 % 210 = 0 → checkB7Loop has3 w6 s6 lo7 ub7 fuel b7 = true →
    ∀ {p7 : ℕ}, p7.Prime → 7 < p7 → lo7 ≤ p7 → p7 ≤ ub7 → b7 ≤ p7 →
    w6 * p7 * (p7 + 2) < LIMIT →
    checkP7 has3 w6 s6 lo7 ub7 p7 = true
  | 0, _, _, _, _, _, _, _, h, _, _, _, _, _, _, _ => by simp [checkB7Loop] at h
  | fuel + 1, has3, w6, s6, lo7, ub7, b7, hmod, h, p7, hp7, hp7_7, hlo, hub, hb7, hlim => by
    simp only [checkB7Loop] at h
    have hlim_b : w6 * b7 * (b7 + 2) < LIMIT := by
      have h1 : b7 * (b7 + 2) ≤ p7 * (p7 + 2) := Nat.mul_le_mul hb7 (by omega)
      have h2 := Nat.mul_le_mul_left w6 h1
      linarith only [h2, hlim, show w6 * b7 * (b7 + 2) = w6 * (b7 * (b7 + 2)) by ring,
        show w6 * p7 * (p7 + 2) = w6 * (p7 * (p7 + 2)) by ring]
    have hf : (Nat.blt ub7 b7 || Nat.ble LIMIT (w6 * b7 * (b7 + 2))) = false := by
      simp [blt_false (by omega : b7 ≤ ub7), ble_false hlim_b]
    rw [hf] at h; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
    by_cases hlt : p7 < b7 + 210
    · have hr_mem : p7 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp7 hp7_7
      have hp7_eq : b7 + p7 % 210 = p7 := by omega
      have hall := List.all_eq_true.mp h.1 (p7 % 210) hr_mem
      rwa [hp7_eq] at hall
    · have hmod' : (b7 + 210) % 210 = 0 := by omega
      exact checkB7Loop_sound fuel hmod' h.2 hp7 hp7_7 hlo hub (by omega) hlim

lemma checkW6_sound {has3 : Bool} {w6 s6 p6 p7 e7 p8 e8 : ℕ}
    (hp7 : p7.Prime) (hp8 : p8.Prime) (hp7_59 : 59 < p7) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hh3 : has3 = Nat.beq (s6 % 3) 0)
    (hdef6 : s6 < 2 * w6) (hdef7 : s6 * powSum p7 e7 < 2 * (w6 * p7 ^ e7))
    (hlim : w6 * p7 ^ e7 * p8 ^ e8 < LIMIT)
    (hab : 2 * (w6 * p7 ^ e7 * p8 ^ e8) < s6 * powSum p7 e7 * powSum p8 e8)
    (hnot9 : ¬ 9 ∣ s6 * powSum p7 e7)
    (hchk : checkW6 has3 w6 s6 p6 = true) :
    checkW7 (Nat.beq ((s6 * powSum p7 e7) % 3) 0) p7 (w6 * p7 ^ e7) (s6 * powSum p7 e7) = true := by
  simp only [checkW6] at hchk
  rw [ble_false (by omega)] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  set d6 := 2 * w6 - s6
  have hd6_pos : 0 < d6 := by omega
  have hlo7_div : s6 / d6 + 1 ≤ p7 :=
    div_add_one_le_of_lt hd6_pos (deficient_lower_p hp7.pos he7 hdef6 hdef7)
  set lo7 := if Nat.ble (p6 + 2) (s6 / d6 + 1) then s6 / d6 + 1 else p6 + 2
  have hlo7 : lo7 ≤ p7 := by
    dsimp only [lo7]
    split_ifs <;> omega
  have hab2 : 2 * w6 * (p7 - 1) * (p7 + 1) < s6 * p7 * (p7 + 2) := by
    have h0 := ab_tail2 hp7.one_lt hp8.one_lt hp7.one_lt (by omega : 1 < p7 + 2) le_rfl hp78 hab
    have ha : (p7 + 2) - 1 = p7 + 1 := by omega
    simpa [ha] using h0
  have hub7 : p7 ≤ (2 * s6) / d6 + 1 :=
    le_div_add_one_of_mul_lt hd6_pos (d_bound_tail2 hdef6 (by omega) hab2)
  have hb7_le : (lo7 / 210) * 210 ≤ p7 := by
    have := Nat.div_mul_le_self lo7 210
    omega
  have hlim7e : w6 * p7 ^ e7 * (p7 + 2) < LIMIT :=
    lt_of_le_of_lt (Nat.mul_le_mul_left (w6 * p7 ^ e7)
      (le_trans hp78 (Nat.le_self_pow (n := e8) (by omega) p8))) hlim
  have hlim7 : w6 * p7 * (p7 + 2) < LIMIT :=
    lt_of_le_of_lt (Nat.mul_le_mul_right (p7 + 2)
      (Nat.mul_le_mul_left w6 (Nat.le_self_pow (n := e7) (by omega) p7))) hlim7e
  have hmod0 : ((lo7 / 210) * 210) % 210 = 0 := Nat.mul_mod_left _ 210
  have hp7_chk := checkB7Loop_sound 65 hmod0 hchk hp7 (by omega) hlo7 hub7 hb7_le hlim7
  simp only [checkP7] at hp7_chk
  have hf : (Nat.blt p7 lo7 || Nat.blt ((2 * s6) / d6 + 1) p7 ||
      Nat.ble LIMIT (w6 * p7 * (p7 + 2)) || hasSmallFactor59 p7) = false := by
    simp [blt_false hlo7, blt_false hub7, ble_false hlim7, hasSmallFactor59_false_of_prime hp7 hp7_59]
  rw [hf] at hp7_chk; simp only [Bool.false_eq_true, ↓reduceIte] at hp7_chk
  have hstart : checkP7Pow has3 w6 s6 p7 6 (p7 ^ 1) (powSum p7 1) = true := by
    simpa [pow_one, powSum] using hp7_chk
  exact checkP7Pow_sound 6 hp7.pos hh3 hstart e7 he7 hlim7e hdef7 hnot9

lemma checkP6Pow_sound : ∀ (fuel : ℕ) {has3 : Bool} {w5 s5 p6 k : ℕ},
    1 ≤ p6 → has3 = Nat.beq (s5 % 3) 0 →
    checkP6Pow has3 w5 s5 p6 fuel (p6 ^ k) (powSum p6 k) = true →
    ∀ e6, k ≤ e6 → w5 * p6 ^ e6 * (p6 + 2) * (p6 + 4) < LIMIT →
    s5 * powSum p6 e6 < 2 * (w5 * p6 ^ e6) →
    ¬ 9 ∣ s5 * powSum p6 e6 →
    checkW6 (Nat.beq ((s5 * powSum p6 e6) % 3) 0) (w5 * p6 ^ e6) (s5 * powSum p6 e6) p6 = true
  | 0, _, _, _, _, _, _, _, h, _, _, _, _, _ => by simp [checkP6Pow] at h
  | fuel + 1, has3, w5, s5, p6, k, hp6, hh3, h, e6, hke, hlim, hdef, hnot9 => by
    simp only [checkP6Pow] at h
    have hlim_k : w5 * p6 ^ k * (p6 + 2) * (p6 + 4) < LIMIT :=
      lt_of_le_of_lt (Nat.mul_le_mul_right (p6 + 4) (Nat.mul_le_mul_right (p6 + 2)
        (Nat.mul_le_mul_left w5 (Nat.pow_le_pow_right hp6 hke)))) hlim
    rw [ble_false hlim_k] at h; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
    by_cases heq : e6 = k
    · subst heq
      have h1 := h.1
      have hnot_kill : ¬ (Nat.beq (powSum p6 e6 % 9) 0 || (has3 && Nat.beq (powSum p6 e6 % 3) 0)) = true := by
        intro hc
        rcases Bool.or_eq_true_iff.mp hc with h9 | h33
        · exact hnot9 (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp h9)) _)
        · rcases Bool.and_eq_true_iff.mp h33 with ⟨hc1, hc2⟩
          exact hnot9 (mul_dvd_mul (Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp (hh3 ▸ hc1)))
            (Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp hc2)))
      rw [if_neg hnot_kill] at h1
      rw [ble_false hdef] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
      rw [beq_mod3_mul, ← hh3]; exact h1
    · have hnext : checkP6Pow has3 w5 s5 p6 fuel (p6 ^ (k + 1)) (powSum p6 (k + 1)) = true := by
        rw [pow_succ, powSum]; exact h.2
      exact checkP6Pow_sound fuel hp6 hh3 hnext e6 (by omega) hlim hdef hnot9

lemma checkP6_sound {has3 : Bool} {w5 s5 lo6 ub6 p6 e6 p7 e7 p8 e8 : ℕ}
    (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_59 : 59 < p6) (hp6_lo : lo6 ≤ p6) (hp6_ub : p6 ≤ ub6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hh3 : has3 = Nat.beq (s5 % 3) 0)
    (hdef6 : s5 * powSum p6 e6 < 2 * (w5 * p6 ^ e6))
    (hlim : w5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 < LIMIT)
    (hab : 2 * (w5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < s5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot9_6 : ¬ 9 ∣ s5 * powSum p6 e6)
    (hchk : checkP6 has3 w5 s5 lo6 ub6 p6 = true) :
    checkW6 (Nat.beq ((s5 * powSum p6 e6) % 3) 0) (w5 * p6 ^ e6) (s5 * powSum p6 e6) p6 = true := by
  have hp68 : p6 + 4 ≤ p8 := by omega
  have hlim6e : w5 * p6 ^ e6 * (p6 + 2) * (p6 + 4) < LIMIT := by
    have h1 : p6 + 2 ≤ p7 ^ e7 := le_trans hp67 (Nat.le_self_pow (n := e7) (by omega) p7)
    have h2 : p6 + 4 ≤ p8 ^ e8 := le_trans hp68 (Nat.le_self_pow (n := e8) (by omega) p8)
    have h3' : w5 * p6 ^ e6 * (p6 + 2) * (p6 + 4) ≤ w5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
    exact lt_of_le_of_lt h3' hlim
  have hlim6 : w5 * p6 * (p6 + 2) * (p6 + 4) < LIMIT :=
    lt_of_le_of_lt (Nat.mul_le_mul_right (p6 + 4) (Nat.mul_le_mul_right (p6 + 2)
      (Nat.mul_le_mul_left w5 (Nat.le_self_pow (n := e6) (by omega) p6)))) hlim6e
  have hab3 : 2 * w5 * (p6 - 1) * (p6 + 1) * (p6 + 3) < s5 * p6 * (p6 + 2) * (p6 + 4) := by
    have h0 := ab_tail3 hp6.one_lt hp7.one_lt hp8.one_lt hp6.one_lt (by omega : 1 < p6 + 2)
      (by omega : 1 < p6 + 4) le_rfl hp67 hp68 hab
    have ha : (p6 + 2) - 1 = p6 + 1 := by omega
    have hb : (p6 + 4) - 1 = p6 + 3 := by omega
    simpa [ha, hb] using h0
  simp only [checkP6] at hchk
  have hf1 : (Nat.blt p6 lo6 || Nat.blt ub6 p6 || Nat.ble LIMIT (w5 * p6 * (p6 + 2) * (p6 + 4)) ||
      hasSmallFactor59 p6) = false := by
    simp [blt_false hp6_lo, blt_false hp6_ub, ble_false hlim6, hasSmallFactor59_false_of_prime hp6 hp6_59]
  rw [hf1] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  rw [ble_false hab3] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  have hstart : checkP6Pow has3 w5 s5 p6 6 (p6 ^ 1) (powSum p6 1) = true := by
    simpa [pow_one, powSum] using hchk
  exact checkP6Pow_sound 6 hp6.pos hh3 hstart e6 he6 hlim6e hdef6 hnot9_6

lemma get_checkW7_case {has3 : Bool} {w5 s5 lo6 ub6 p6 e6 p7 e7 p8 e8 : ℕ}
    (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : lo6 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hlo6_ge : 59 < lo6) (hs5_lt : s5 < 2 * w5) (hub_ok : (3 * s5) / (2 * w5 - s5) + 1 ≤ ub6)
    (hh3 : has3 = Nat.beq (s5 % 3) 0)
    (hdef6 : s5 * powSum p6 e6 < 2 * (w5 * p6 ^ e6))
    (hdef7 : s5 * powSum p6 e6 * powSum p7 e7 < 2 * (w5 * p6 ^ e6 * p7 ^ e7))
    (hlim : w5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 < LIMIT)
    (hab : 2 * (w5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < s5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot9_7 : ¬ 9 ∣ s5 * powSum p6 e6 * powSum p7 e7)
    (hchk : lo6 ≤ p6 → p6 ≤ ub6 → checkP6 has3 w5 s5 lo6 ub6 p6 = true) :
    checkW7 (Nat.beq ((s5 * powSum p6 e6 * powSum p7 e7) % 3) 0) p7
      (w5 * p6 ^ e6 * p7 ^ e7) (s5 * powSum p6 e6 * powSum p7 e7) = true := by
  have hab3 : 2 * w5 * (p6 - 1) * (p6 + 1) * (p6 + 3) < s5 * p6 * (p6 + 2) * (p6 + 4) := by
    have h0 := ab_tail3 hp6.one_lt hp7.one_lt hp8.one_lt hp6.one_lt (by omega : 1 < p6 + 2)
      (by omega : 1 < p6 + 4) le_rfl hp67 (by omega) hab
    have ha : (p6 + 2) - 1 = p6 + 1 := by omega
    have hb : (p6 + 4) - 1 = p6 + 3 := by omega
    simpa [ha, hb] using h0
  have hd_pos : 0 < 2 * w5 - s5 := by omega
  have hp6_ub : p6 ≤ ub6 :=
    le_trans (le_div_add_one_of_mul_lt hd_pos (d_bound_tail3 hs5_lt (by omega) hab3)) hub_ok
  have hnot9_6 : ¬ 9 ∣ s5 * powSum p6 e6 := fun h => hnot9_7 (dvd_mul_of_dvd_left h _)
  have hchk_w6 := checkP6_sound hp6 hp7 hp8 (by omega) hp6_lo hp6_ub hp67 hp78 he6 he7 he8 hh3
    hdef6 hlim hab hnot9_6 (hchk hp6_lo hp6_ub)
  exact checkW6_sound hp7 hp8 (by omega) hp67 hp78 he7 he8 rfl hdef6 hdef7 hlim hab hnot9_7 hchk_w6

lemma get_checkW7_case_cap {has3 : Bool} {w5 s5 lo6 ub6 p6 e6 p7 e7 p8 e8 : ℕ}
    (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : lo6 ≤ p6) (hp6_ub : p6 ≤ ub6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hlo6_ge : 59 < lo6) (hh3 : has3 = Nat.beq (s5 % 3) 0)
    (hdef6 : s5 * powSum p6 e6 < 2 * (w5 * p6 ^ e6))
    (hdef7 : s5 * powSum p6 e6 * powSum p7 e7 < 2 * (w5 * p6 ^ e6 * p7 ^ e7))
    (hlim : w5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 < LIMIT)
    (hab : 2 * (w5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < s5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot9_7 : ¬ 9 ∣ s5 * powSum p6 e6 * powSum p7 e7)
    (hchk : checkP6 has3 w5 s5 lo6 ub6 p6 = true) :
    checkW7 (Nat.beq ((s5 * powSum p6 e6 * powSum p7 e7) % 3) 0) p7
      (w5 * p6 ^ e6 * p7 ^ e7) (s5 * powSum p6 e6 * powSum p7 e7) = true := by
  have hnot9_6 : ¬ 9 ∣ s5 * powSum p6 e6 := fun h => hnot9_7 (dvd_mul_of_dvd_left h _)
  have hchk_w6 := checkP6_sound hp6 hp7 hp8 (by omega) hp6_lo hp6_ub hp67 hp78 he6 he7 he8 hh3
    hdef6 hlim hab hnot9_6 hchk
  exact checkW6_sound hp7 hp8 (by omega) hp67 hp78 he7 he8 rfl hdef6 hdef7 hlim hab hnot9_7 hchk_w6

/- ### Kernel certificates for `3213_31_H1_conn` -/

theorem ok_t3_1_1_0 : checkBoxB6 false 32171769 62873600 61 129 0 MOD210_COP = true := by decide +kernel
lemma ok_t3_1_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 129) :
    checkP6 false 32171769 62873600 61 129 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_1_1_0 _ hr

theorem ok_t3_1_2_0 : checkBoxB6 true 997324839 1951046400 61 135 0 MOD210_COP = true := by decide +kernel
lemma ok_t3_1_2_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 135) :
    checkP6 true 997324839 1951046400 61 135 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_1_2_0 _ hr

theorem ok_t3_1_3_0 : checkBoxB6 false 30917070009 60484403200 61 135 0 MOD210_COP = true := by decide +kernel
lemma ok_t3_1_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 135) :
    checkP6 false 30917070009 60484403200 61 135 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_1_3_0 _ hr

theorem ok_t3_1_4_0 : checkBoxB6 false 958429170279 1875018464000 61 135 0 MOD210_COP = true := by decide +kernel
lemma ok_t3_1_4_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 135) :
    checkP6 false 958429170279 1875018464000 61 135 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_1_4_0 _ hr

theorem ok_t3_1_6_0 : checkBoxB6 false 921050432638119 1801892806777600 61 135 0 MOD210_COP = true := by decide +kernel
lemma ok_t3_1_6_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 135) :
    checkP6 false 921050432638119 1801892806777600 61 135 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_1_6_0 _ hr

theorem ok_t3_2_1_0 : checkBoxB6 true 611263611 1197742080 61 145 0 MOD210_COP = true := by decide +kernel
lemma ok_t3_2_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 145) :
    checkP6 true 611263611 1197742080 61 145 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_2_1_0 _ hr

theorem ok_t3_2_3_0 : checkBoxB6 true 587424330171 1152227880960 61 153 0 MOD210_COP = true := by decide +kernel
lemma ok_t3_2_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 153) :
    checkP6 true 587424330171 1152227880960 61 153 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_2_3_0 _ hr

theorem ok_t3_2_4_0 : checkBoxB6 true 18210154235301 35719101739200 61 153 0 MOD210_COP = true := by decide +kernel
lemma ok_t3_2_4_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 153) :
    checkP6 true 18210154235301 35719101739200 61 153 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_2_4_0 _ hr

theorem ok_t3_3_1_0 : checkBoxB6 false 11614008609 22760243200 61 146 0 MOD210_COP = true := by decide +kernel
lemma ok_t3_3_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 146) :
    checkP6 false 11614008609 22760243200 61 146 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_3_1_0 _ hr

theorem ok_t3_3_2_0 : checkBoxB6 true 360034266879 706278796800 61 154 0 MOD210_COP = true := by decide +kernel
lemma ok_t3_3_2_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 154) :
    checkP6 true 360034266879 706278796800 61 154 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_3_2_0 _ hr

theorem ok_t3_3_3_0 : checkBoxB6 false 11161062273249 21895353958400 61 154 0 MOD210_COP = true := by decide +kernel
lemma ok_t3_3_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 154) :
    checkP6 false 11161062273249 21895353958400 61 154 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_3_3_0 _ hr

theorem ok_t3_3_4_0 : checkBoxB6 false 345992930470719 678756683968000 61 154 0 MOD210_COP = true := by decide +kernel
lemma ok_t3_3_4_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 154) :
    checkP6 false 345992930470719 678756683968000 61 154 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_3_4_0 _ hr

theorem ok_t3_4_1_0 : checkBoxB6 false 220666163571 432447764480 61 147 0 MOD210_COP = true := by decide +kernel
lemma ok_t3_4_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 147) :
    checkP6 false 220666163571 432447764480 61 147 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_4_1_0 _ hr

theorem ok_t3_4_2_0 : checkBoxB6 true 6840651070701 13419394691520 61 154 0 MOD210_COP = true := by decide +kernel
lemma ok_t3_4_2_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 154) :
    checkP6 true 6840651070701 13419394691520 61 154 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_4_2_0 _ hr

theorem ok_t3_4_3_0 : checkBoxB6 false 212060183191731 416014749429760 61 154 0 MOD210_COP = true := by decide +kernel
lemma ok_t3_4_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 154) :
    checkP6 false 212060183191731 416014749429760 61 154 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_4_3_0 _ hr

theorem ok_t3_5_1_0 : checkBoxB6 true 4192657107849 8216510668800 61 147 0 MOD210_COP = true := by decide +kernel
lemma ok_t3_5_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 147) :
    checkP6 true 4192657107849 8216510668800 61 147 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_5_1_0 _ hr

theorem ok_t3_6_1_0 : checkBoxB6 false 79660485049131 156113705850880 61 147 0 MOD210_COP = true := by decide +kernel
lemma ok_t3_6_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 147) :
    checkP6 false 79660485049131 156113705850880 61 147 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_6_1_0 _ hr

theorem ok_t3_6_2_0 : checkBoxB6 true 2469475036523061 4844403434685120 61 154 0 MOD210_COP = true := by decide +kernel
lemma ok_t3_6_2_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 154) :
    checkP6 true 2469475036523061 4844403434685120 61 154 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t3_6_2_0 _ hr

theorem ok_t4_1_1_0 : checkBoxB6 false 96515307 190192640 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t4_1_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 false 96515307 190192640 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_1_1_0 _ hr

theorem ok_t4_1_2_0 : checkBoxB6 true 2991974517 5901915360 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t4_1_2_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 true 2991974517 5901915360 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_1_2_0 _ hr

theorem ok_t4_1_3_0 : checkBoxB6 false 92751210027 182965319680 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t4_1_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 false 92751210027 182965319680 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_1_3_0 _ hr

theorem ok_t4_1_4_0 : checkBoxB6 false 2875287510837 5671930853600 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t4_1_4_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 false 2875287510837 5671930853600 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_1_4_0 _ hr

theorem ok_t4_1_6_0 : checkBoxB6 false 2763151297914357 5450725740502240 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t4_1_6_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 false 2763151297914357 5450725740502240 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_1_6_0 _ hr

theorem ok_t4_2_1_0 : checkBoxB6 true 1833790833 3623169792 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t4_2_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 true 1833790833 3623169792 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_2_1_0 _ hr

theorem ok_t4_2_3_0 : checkBoxB6 true 1762272990513 3485489339904 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t4_2_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 true 1762272990513 3485489339904 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_2_3_0 _ hr

theorem ok_t4_2_4_0 : checkBoxB6 true 54630462705903 108050282761080 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t4_2_4_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 true 54630462705903 108050282761080 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_2_4_0 _ hr

theorem ok_t4_3_1_0 : checkBoxB6 false 34842025827 68849735680 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t4_3_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 false 34842025827 68849735680 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_3_1_0 _ hr

theorem ok_t4_3_2_0 : checkBoxB6 true 1080102800637 2136493360320 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t4_3_2_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 true 1080102800637 2136493360320 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_3_2_0 _ hr

theorem ok_t4_3_3_0 : checkBoxB6 false 33483186819747 66233445724160 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t4_3_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 false 33483186819747 66233445724160 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_3_3_0 _ hr

theorem ok_t4_3_4_0 : checkBoxB6 false 1037978791412157 2053238969003200 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t4_3_4_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 false 1037978791412157 2053238969003200 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_3_4_0 _ hr

theorem ok_t4_4_1_0 : checkBoxB6 false 661998490713 1308154487552 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t4_4_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 false 661998490713 1308154487552 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_4_1_0 _ hr

theorem ok_t4_4_2_0 : checkBoxB6 true 20521953212103 40593668941848 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t4_4_2_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 true 20521953212103 40593668941848 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_4_2_0 _ hr

theorem ok_t4_4_3_0 : checkBoxB6 false 636180549575193 1258444617025024 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t4_4_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 false 636180549575193 1258444617025024 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_4_3_0 _ hr

theorem ok_t4_5_1_0 : checkBoxB6 true 12577971323547 24854944773120 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t4_5_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 true 12577971323547 24854944773120 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_5_1_0 _ hr

theorem ok_t4_6_1_0 : checkBoxB6 false 238981455147393 472243960198912 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t4_6_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 false 238981455147393 472243960198912 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_6_1_0 _ hr

theorem ok_t5_1_1_0 : checkBoxB6 false 289545921 572149760 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t5_1_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 false 289545921 572149760 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t5_1_1_0 _ hr

theorem ok_t5_1_2_0 : checkBoxB6 true 8975923551 17754522240 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t5_1_2_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 true 8975923551 17754522240 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t5_1_2_0 _ hr

theorem ok_t5_1_3_0 : checkBoxB6 false 278253630081 550408069120 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t5_1_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 false 278253630081 550408069120 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t5_1_3_0 _ hr

theorem ok_t5_1_4_0 : checkBoxB6 false 8625862532511 17062668022400 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t5_1_4_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 false 8625862532511 17062668022400 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t5_1_4_0 _ hr

theorem ok_t5_2_1_0 : checkBoxB6 true 5501372499 10899452928 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t5_2_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 true 5501372499 10899452928 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t5_2_1_0 _ hr

theorem ok_t5_2_3_0 : checkBoxB6 true 5286818971539 10485273716736 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t5_2_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 true 5286818971539 10485273716736 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t5_2_3_0 _ hr

theorem ok_t5_2_4_0 : checkBoxB6 true 163891388117709 325043825826720 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t5_2_4_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 true 163891388117709 325043825826720 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t5_2_4_0 _ hr

theorem ok_t5_3_1_0 : checkBoxB6 false 104526077481 207118213120 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t5_3_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 false 104526077481 207118213120 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t5_3_1_0 _ hr

theorem ok_t5_3_2_0 : checkBoxB6 true 3240308401911 6427137050880 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t5_3_2_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 true 3240308401911 6427137050880 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t5_3_2_0 _ hr

theorem ok_t5_3_3_0 : checkBoxB6 false 100449560459241 199247721021440 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t5_3_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 false 100449560459241 199247721021440 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t5_3_3_0 _ hr

theorem ok_t5_3_4_0 : checkBoxB6 false 3113936374236471 6176685824108800 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t5_3_4_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 false 3113936374236471 6176685824108800 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t5_3_4_0 _ hr

theorem ok_t5_4_1_0 : checkBoxB6 false 1985995472139 3935274656768 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t5_4_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 false 1985995472139 3935274656768 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t5_4_1_0 _ hr

theorem ok_t5_4_2_0 : checkBoxB6 true 61565859636309 122116491692832 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t5_4_2_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 true 61565859636309 122116491692832 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t5_4_2_0 _ hr

theorem ok_t5_4_3_0 : checkBoxB6 false 1908541648725579 3785734219810816 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t5_4_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 false 1908541648725579 3785734219810816 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t5_4_3_0 _ hr

theorem ok_t5_5_1_0 : checkBoxB6 true 37733913970641 74770247086080 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t5_5_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 true 37733913970641 74770247086080 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t5_5_1_0 _ hr

theorem ok_t5_6_1_0 : checkBoxB6 false 716944365442179 1420634723243008 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t5_6_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 false 716944365442179 1420634723243008 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t5_6_1_0 _ hr

theorem ok_t6_1_1_0 : checkBoxB6 false 868637763 1718021120 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t6_1_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 false 868637763 1718021120 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_1_1_0 _ hr

theorem ok_t6_1_2_0 : checkBoxB6 true 26927770653 53312342880 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t6_1_2_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 true 26927770653 53312342880 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_1_2_0 _ hr

theorem ok_t6_1_3_0 : checkBoxB6 false 834760890243 1652736317440 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t6_1_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 false 834760890243 1652736317440 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_1_3_0 _ hr

theorem ok_t6_1_4_0 : checkBoxB6 false 25877587597533 51234879528800 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t6_1_4_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 false 25877587597533 51234879528800 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_1_4_0 _ hr

theorem ok_t6_2_1_0 : checkBoxB6 true 16504117497 32728302336 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t6_2_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 true 16504117497 32728302336 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_2_1_0 _ hr

theorem ok_t6_2_3_0 : checkBoxB6 true 15860456914617 31484626847232 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t6_2_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 true 15860456914617 31484626847232 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_2_3_0 _ hr

theorem ok_t6_2_4_0 : checkBoxB6 true 491674164353127 976024455023640 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t6_2_4_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 true 491674164353127 976024455023640 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_2_4_0 _ hr

theorem ok_t6_3_1_0 : checkBoxB6 false 313578232443 621923645440 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t6_3_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 false 313578232443 621923645440 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_3_1_0 _ hr

theorem ok_t6_3_2_0 : checkBoxB6 true 9720925205733 19299068122560 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t6_3_2_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 true 9720925205733 19299068122560 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_3_2_0 _ hr

theorem ok_t6_3_3_0 : checkBoxB6 false 301348681377723 598290546913280 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t6_3_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 false 301348681377723 598290546913280 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_3_3_0 _ hr

theorem ok_t6_4_1_0 : checkBoxB6 false 5957986416417 11816635164416 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t6_4_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 false 5957986416417 11816635164416 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_4_1_0 _ hr

theorem ok_t6_4_2_0 : checkBoxB6 true 184697578908927 366684959945784 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t6_4_2_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 true 184697578908927 366684959945784 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_4_2_0 _ hr

theorem ok_t6_5_1_0 : checkBoxB6 true 113201741911923 224516154024960 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t6_5_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 true 113201741911923 224516154024960 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_5_1_0 _ hr

theorem ok_t6_6_1_0 : checkBoxB6 false 2150833096326537 4265807012375296 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t6_6_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 false 2150833096326537 4265807012375296 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_6_1_0 _ hr

theorem ok_t7_1_1_0 : checkBoxB6 false 2605913289 5155635200 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t7_1_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 false 2605913289 5155635200 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_1_0 _ hr

theorem ok_t7_1_2_0 : checkBoxB6 true 80783311959 159985804800 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t7_1_2_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 true 80783311959 159985804800 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_2_0 _ hr

theorem ok_t7_1_3_0 : checkBoxB6 false 2504282670729 4959721062400 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t7_1_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 false 2504282670729 4959721062400 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_3_0 _ hr

theorem ok_t7_1_4_0 : checkBoxB6 false 77632762792599 153751514048000 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t7_1_4_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 false 77632762792599 153751514048000 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_1_4_0 _ hr

theorem ok_t7_2_1_0 : checkBoxB6 true 49512352491 98214850560 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t7_2_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 true 49512352491 98214850560 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_2_1_0 _ hr

theorem ok_t7_2_3_0 : checkBoxB6 true 47581370743851 94482686238720 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t7_2_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 true 47581370743851 94482686238720 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_2_3_0 _ hr

theorem ok_t7_2_4_0 : checkBoxB6 true 1475022493059381 2928966342614400 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t7_2_4_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 true 1475022493059381 2928966342614400 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_2_4_0 _ hr

theorem ok_t7_3_1_0 : checkBoxB6 false 940734697329 1866339942400 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t7_3_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 false 940734697329 1866339942400 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_3_1_0 _ hr

theorem ok_t7_3_2_0 : checkBoxB6 true 29162775617199 57914861337600 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t7_3_2_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 true 29162775617199 57914861337600 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_3_2_0 _ hr

theorem ok_t7_3_3_0 : checkBoxB6 false 904046044133169 1795419024588800 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t7_3_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 false 904046044133169 1795419024588800 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_3_3_0 _ hr

theorem ok_t7_4_1_0 : checkBoxB6 false 17873959249251 35460716687360 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t7_4_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 false 17873959249251 35460716687360 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_4_1_0 _ hr

theorem ok_t7_4_2_0 : checkBoxB6 true 554092736726781 1100390364704640 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t7_4_2_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 true 554092736726781 1100390364704640 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_4_2_0 _ hr

theorem ok_t7_5_1_0 : checkBoxB6 true 339605225735769 673753874841600 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t7_5_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 true 339605225735769 673753874841600 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t7_5_1_0 _ hr

theorem ok_t8_1_1_0 : checkBoxB6 false 7817739867 15468477440 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t8_1_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 false 7817739867 15468477440 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t8_1_1_0 _ hr

theorem ok_t8_1_2_0 : checkBoxB6 true 242349935877 480006190560 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t8_1_2_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 true 242349935877 480006190560 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t8_1_2_0 _ hr

theorem ok_t8_1_3_0 : checkBoxB6 false 7512848012187 14880675297280 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t8_1_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 false 7512848012187 14880675297280 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t8_1_3_0 _ hr

theorem ok_t8_1_4_0 : checkBoxB6 false 232898288377797 461301417605600 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t8_1_4_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 false 232898288377797 461301417605600 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t8_1_4_0 _ hr

theorem ok_t8_2_1_0 : checkBoxB6 true 148537057473 294674495232 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t8_2_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 true 148537057473 294674495232 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t8_2_1_0 _ hr

theorem ok_t8_2_3_0 : checkBoxB6 true 142744112231553 283476864413184 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t8_2_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 true 142744112231553 283476864413184 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t8_2_3_0 _ hr

theorem ok_t8_3_1_0 : checkBoxB6 false 2822204091987 5599588833280 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t8_3_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 false 2822204091987 5599588833280 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t8_3_1_0 _ hr

theorem ok_t8_3_2_0 : checkBoxB6 true 87488326851597 173762240982720 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t8_3_2_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 true 87488326851597 173762240982720 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t8_3_2_0 _ hr

theorem ok_t8_3_3_0 : checkBoxB6 false 2712138132399507 5386804457615360 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t8_3_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 false 2712138132399507 5386804457615360 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t8_3_3_0 _ hr

theorem ok_t8_4_1_0 : checkBoxB6 false 53621877747753 106392961256192 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t8_4_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 false 53621877747753 106392961256192 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t8_4_1_0 _ hr

theorem ok_t8_4_2_0 : checkBoxB6 true 1662278210180343 3301506578981208 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t8_4_2_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 true 1662278210180343 3301506578981208 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t8_4_2_0 _ hr

theorem ok_t8_5_1_0 : checkBoxB6 true 1018815677207307 2021467037291520 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t8_5_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 true 1018815677207307 2021467037291520 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t8_5_1_0 _ hr

theorem ok_t9_1_1_0 : checkBoxB6 false 23453219601 46407004160 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t9_1_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 false 23453219601 46407004160 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t9_1_1_0 _ hr

theorem ok_t9_1_2_0 : checkBoxB6 true 727049807631 1440067347840 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t9_1_2_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 true 727049807631 1440067347840 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t9_1_2_0 _ hr

theorem ok_t9_1_3_0 : checkBoxB6 false 22538544036561 44643538001920 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t9_1_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 false 22538544036561 44643538001920 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t9_1_3_0 _ hr

theorem ok_t9_1_4_0 : checkBoxB6 false 698694865133391 1383951128278400 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t9_1_4_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 false 698694865133391 1383951128278400 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t9_1_4_0 _ hr

theorem ok_t9_2_1_0 : checkBoxB6 true 445611172419 884053429248 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t9_2_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 true 445611172419 884053429248 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t9_2_1_0 _ hr

theorem ok_t9_2_3_0 : checkBoxB6 true 428232336694659 850459398936576 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t9_2_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 true 428232336694659 850459398936576 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t9_2_3_0 _ hr

theorem ok_t9_3_1_0 : checkBoxB6 false 8466612275961 16799335505920 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t9_3_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 false 8466612275961 16799335505920 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t9_3_1_0 _ hr

theorem ok_t9_3_2_0 : checkBoxB6 true 262464980554791 521304379918080 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t9_3_2_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 true 262464980554791 521304379918080 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t9_3_2_0 _ hr

theorem ok_t9_4_1_0 : checkBoxB6 false 160865633243259 319189694962688 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t9_4_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 false 160865633243259 319189694962688 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t9_4_1_0 _ hr

theorem ok_t9_5_1_0 : checkBoxB6 true 3056447031621921 6064606524641280 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t9_5_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 true 3056447031621921 6064606524641280 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t9_5_1_0 _ hr

theorem ok_t10_1_1_0 : checkBoxB6 false 70359658803 139222584320 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t10_1_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 false 70359658803 139222584320 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t10_1_1_0 _ hr

theorem ok_t10_1_2_0 : checkBoxB6 true 2181149422893 4320250819680 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t10_1_2_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 true 2181149422893 4320250819680 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t10_1_2_0 _ hr

theorem ok_t10_1_3_0 : checkBoxB6 false 67615632109683 133932126115840 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t10_1_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 false 67615632109683 133932126115840 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t10_1_3_0 _ hr

theorem ok_t10_1_4_0 : checkBoxB6 false 2096084595400173 4151900260296800 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t10_1_4_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 false 2096084595400173 4151900260296800 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t10_1_4_0 _ hr

theorem ok_t10_2_1_0 : checkBoxB6 true 1336833517257 2652190231296 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t10_2_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 true 1336833517257 2652190231296 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t10_2_1_0 _ hr

theorem ok_t10_2_3_0 : checkBoxB6 true 1284697010083977 2551407002506752 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t10_2_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 true 1284697010083977 2551407002506752 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t10_2_3_0 _ hr

theorem ok_t10_3_1_0 : checkBoxB6 false 25399836827883 50398575523840 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t10_3_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 false 25399836827883 50398575523840 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t10_3_1_0 _ hr

theorem ok_t10_3_2_0 : checkBoxB6 true 787394941664373 1563930796724160 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t10_3_2_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 true 787394941664373 1563930796724160 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t10_3_2_0 _ hr

theorem ok_t10_4_1_0 : checkBoxB6 false 482596899729777 957579896082176 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t10_4_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 false 482596899729777 957579896082176 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t10_4_1_0 _ hr

theorem ok_t11_1_1_0 : checkBoxB6 false 211078976409 417669324800 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t11_1_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 false 211078976409 417669324800 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t11_1_1_0 _ hr

theorem ok_t11_1_2_0 : checkBoxB6 true 6543448268679 12960801235200 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t11_1_2_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 true 6543448268679 12960801235200 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t11_1_2_0 _ hr

theorem ok_t11_1_3_0 : checkBoxB6 false 202846896329049 401797890457600 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t11_1_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 false 202846896329049 401797890457600 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t11_1_3_0 _ hr

theorem ok_t11_2_1_0 : checkBoxB6 true 4010500551771 7956600637440 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t11_2_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 true 4010500551771 7956600637440 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t11_2_1_0 _ hr

theorem ok_t11_2_3_0 : checkBoxB6 true 3854091030251931 7654249813217280 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t11_2_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 true 3854091030251931 7654249813217280 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t11_2_3_0 _ hr

theorem ok_t11_3_1_0 : checkBoxB6 false 76199510483649 151196295577600 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t11_3_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 false 76199510483649 151196295577600 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t11_3_1_0 _ hr

theorem ok_t11_3_2_0 : checkBoxB6 true 2362184824993119 4691810047142400 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t11_3_2_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 true 2362184824993119 4691810047142400 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t11_3_2_0 _ hr

theorem ok_t11_4_1_0 : checkBoxB6 false 1447790699189331 2872750499440640 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t11_4_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 false 1447790699189331 2872750499440640 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t11_4_1_0 _ hr

theorem ok_t12_1_1_0 : checkBoxB6 false 633236929227 1253009546240 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t12_1_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 false 633236929227 1253009546240 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t12_1_1_0 _ hr

theorem ok_t12_1_2_0 : checkBoxB6 true 19630344806037 38882452481760 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t12_1_2_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 true 19630344806037 38882452481760 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t12_1_2_0 _ hr

theorem ok_t12_1_3_0 : checkBoxB6 false 608540688987147 1205395183482880 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t12_1_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 false 608540688987147 1205395183482880 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t12_1_3_0 _ hr

theorem ok_t12_2_1_0 : checkBoxB6 true 12031501655313 23869831855872 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t12_2_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 true 12031501655313 23869831855872 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t12_2_1_0 _ hr

theorem ok_t12_3_1_0 : checkBoxB6 false 228598531450947 453589455738880 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t12_3_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 false 228598531450947 453589455738880 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t12_3_1_0 _ hr

theorem ok_t13_1_1_0 : checkBoxB6 false 1899710787681 3759030210560 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t13_1_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 false 1899710787681 3759030210560 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t13_1_1_0 _ hr

theorem ok_t13_1_2_0 : checkBoxB6 true 58891034418111 116647406221440 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t13_1_2_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 true 58891034418111 116647406221440 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t13_1_2_0 _ hr

theorem ok_t13_1_3_0 : checkBoxB6 false 1825622066961441 3616187062558720 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t13_1_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 false 1825622066961441 3616187062558720 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t13_1_3_0 _ hr

theorem ok_t13_2_1_0 : checkBoxB6 true 36094504965939 71609525511168 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t13_2_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 true 36094504965939 71609525511168 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t13_2_1_0 _ hr

theorem ok_t13_3_1_0 : checkBoxB6 false 685795594352841 1360768936222720 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t13_3_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 false 685795594352841 1360768936222720 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t13_3_1_0 _ hr

theorem ok_t14_1_1_0 : checkBoxB6 false 5699132363043 11277092203520 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t14_1_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 false 5699132363043 11277092203520 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t14_1_1_0 _ hr

theorem ok_t14_1_2_0 : checkBoxB6 true 176673103254333 349942267440480 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t14_1_2_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 true 176673103254333 349942267440480 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t14_1_2_0 _ hr

theorem ok_t14_2_1_0 : checkBoxB6 true 108283514897817 214828606477056 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t14_2_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 true 108283514897817 214828606477056 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t14_2_1_0 _ hr

theorem ok_t14_3_1_0 : checkBoxB6 false 2057386783058523 4082307377674240 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t14_3_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 false 2057386783058523 4082307377674240 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t14_3_1_0 _ hr

theorem ok_t16_1_1_0 : checkBoxB6 false 51292191267387 101493836119040 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t16_1_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 false 51292191267387 101493836119040 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t16_1_1_0 _ hr

theorem ok_t16_1_2_0 : checkBoxB6 true 1590057929288997 3149480602068960 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t16_1_2_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 true 1590057929288997 3149480602068960 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t16_1_2_0 _ hr

theorem ok_t16_2_1_0 : checkBoxB6 true 974551634080353 1933457578067712 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t16_2_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 true 974551634080353 1933457578067712 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t16_2_1_0 _ hr

theorem ok_t18_1_1_0 : checkBoxB6 false 461629721406483 913444531358720 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t18_1_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 false 461629721406483 913444531358720 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t18_1_1_0 _ hr

theorem ok_t19_1_1_0 : checkBoxB6 false 1384889164219449 2740333595648000 61 128 0 MOD210_COP = true := by decide +kernel
lemma ok_t19_1_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 61 ≤ p6) (hub : p6 ≤ 128) :
    checkP6 false 1384889164219449 2740333595648000 61 128 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hq : p6 / 210 = 0 := by omega
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t19_1_1_0 _ hr


lemma split_e4 {e4 : ℕ} (hlo : 1 ≤ e4) (hhi : ¬ 8 ≤ e4) (h7 : e4 ≠ 7) :
    e4 = 1 ∨ e4 = 2 ∨ e4 = 3 ∨ e4 = 4 ∨ e4 = 5 ∨ e4 = 6 := by
  have hlt : e4 < 8 := Nat.lt_of_not_le hhi
  interval_cases e4 <;> first | exact absurd rfl h7 | decide

lemma split_e5 {e5 : ℕ} (hlo : 1 ≤ e5) (hhi : ¬ 7 ≤ e5) (h5 : e5 ≠ 5) :
    e5 = 1 ∨ e5 = 2 ∨ e5 = 3 ∨ e5 = 4 ∨ e5 = 6 := by
  have hlt : e5 < 7 := Nat.lt_of_not_le hhi
  interval_cases e5 <;> first | exact absurd rfl h5 | decide

lemma split_e3 {e3 : ℕ} (hlo : 3 ≤ e3) (hhi : ¬ 20 ≤ e3) (h15 : e3 ≠ 15) (h17 : e3 ≠ 17) :
    e3 = 3 ∨ e3 = 4 ∨ e3 = 5 ∨ e3 = 6 ∨ e3 = 7 ∨ e3 = 8 ∨ e3 = 9 ∨ e3 = 10 ∨ e3 = 11 ∨ e3 = 12 ∨ e3 = 13 ∨ e3 = 14 ∨ e3 = 16 ∨ e3 = 18 ∨ e3 = 19 := by
  have hlt : e3 < 20 := Nat.lt_of_not_le hhi
  interval_cases e3 <;> first | exact absurd rfl h15 | exact absurd rfl h17 | decide

lemma check_e3_3 {n e4 e5 p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 61 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (he4_or : e4 = 1 ∨ e4 = 2 ∨ e4 = 3 ∨ e4 = 4 ∨ e4 = 5 ∨ e4 = 6) (he5_or : e5 = 1 ∨ e5 = 2 ∨ e5 = 3 ∨ e5 = 4 ∨ e5 = 6)
    (hn_eq : n = 3 ^ 3 * 7 * 17 ^ 2 * 19 ^ e4 * 31 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (hdef5 : 2456 * powSum 3 3 * powSum 19 e4 * powSum 31 e5 < 2 * (3 ^ 3 * 7 * 17 ^ 2 * 19 ^ e4 * 31 ^ e5))
    (hdef6 : 2456 * powSum 3 3 * powSum 19 e4 * powSum 31 e5 * powSum p6 e6 < 2 * (3 ^ 3 * 7 * 17 ^ 2 * 19 ^ e4 * 31 ^ e5 * p6 ^ e6))
    (hdef7 : 2456 * powSum 3 3 * powSum 19 e4 * powSum 31 e5 * powSum p6 e6 * powSum p7 e7 < 2 * (3 ^ 3 * 7 * 17 ^ 2 * 19 ^ e4 * 31 ^ e5 * p6 ^ e6 * p7 ^ e7))
    (hab_raw : 2 * (3 ^ 3 * 7 * 17 ^ 2 * 19 ^ e4 * 31 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 2456 * powSum 3 3 * powSum 19 e4 * powSum 31 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot9_s7 : ¬ 9 ∣ 2456 * powSum 3 3 * powSum 19 e4 * powSum 31 e5 * powSum p6 e6 * powSum p7 e7) :
    checkW7 (Nat.beq ((2456 * powSum 3 3 * powSum 19 e4 * powSum 31 e5 * powSum p6 e6 * powSum p7 e7) % 3) 0) p7
      (3 ^ 3 * 7 * 17 ^ 2 * 19 ^ e4 * 31 ^ e5 * p6 ^ e6 * p7 ^ e7)
      (2456 * powSum 3 3 * powSum 19 e4 * powSum 31 e5 * powSum p6 e6 * powSum p7 e7) = true := by
  rcases he4_or with rfl | rfl | rfl | rfl | rfl | rfl
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 ^ 3 * 7 * 17 ^ 2 * 19 ^ 1 * 31 ^ 1 = 32171769 := by norm_num
      have hs : 2456 * powSum 3 3 * powSum 19 1 * powSum 31 1 = 62873600 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case (has3 := false) (w5 := 32171769) (s5 := 62873600) (lo6 := 61) (ub6 := 129)
        hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8
        (by norm_num) (by norm_num) (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (fun hlo hub => ok_t3_1_1_p6 hp6 hlo hub)
    · have hw : 3 ^ 3 * 7 * 17 ^ 2 * 19 ^ 1 * 31 ^ 2 = 997324839 := by norm_num
      have hs : 2456 * powSum 3 3 * powSum 19 1 * powSum 31 2 = 1951046400 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case (has3 := true) (w5 := 997324839) (s5 := 1951046400) (lo6 := 61) (ub6 := 135)
        hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8
        (by norm_num) (by norm_num) (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (fun hlo hub => ok_t3_1_2_p6 hp6 hlo hub)
    · have hw : 3 ^ 3 * 7 * 17 ^ 2 * 19 ^ 1 * 31 ^ 3 = 30917070009 := by norm_num
      have hs : 2456 * powSum 3 3 * powSum 19 1 * powSum 31 3 = 60484403200 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case (has3 := false) (w5 := 30917070009) (s5 := 60484403200) (lo6 := 61) (ub6 := 135)
        hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8
        (by norm_num) (by norm_num) (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (fun hlo hub => ok_t3_1_3_p6 hp6 hlo hub)
    · have hw : 3 ^ 3 * 7 * 17 ^ 2 * 19 ^ 1 * 31 ^ 4 = 958429170279 := by norm_num
      have hs : 2456 * powSum 3 3 * powSum 19 1 * powSum 31 4 = 1875018464000 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case (has3 := false) (w5 := 958429170279) (s5 := 1875018464000) (lo6 := 61) (ub6 := 135)
        hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8
        (by norm_num) (by norm_num) (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (fun hlo hub => ok_t3_1_4_p6 hp6 hlo hub)
    · have hw : 3 ^ 3 * 7 * 17 ^ 2 * 19 ^ 1 * 31 ^ 6 = 921050432638119 := by norm_num
      have hs : 2456 * powSum 3 3 * powSum 19 1 * powSum 31 6 = 1801892806777600 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case (has3 := false) (w5 := 921050432638119) (s5 := 1801892806777600) (lo6 := 61) (ub6 := 135)
        hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8
        (by norm_num) (by norm_num) (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (fun hlo hub => ok_t3_1_6_p6 hp6 hlo hub)
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 ^ 3 * 7 * 17 ^ 2 * 19 ^ 2 * 31 ^ 1 = 611263611 := by norm_num
      have hs : 2456 * powSum 3 3 * powSum 19 2 * powSum 31 1 = 1197742080 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case (has3 := true) (w5 := 611263611) (s5 := 1197742080) (lo6 := 61) (ub6 := 145)
        hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8
        (by norm_num) (by norm_num) (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (fun hlo hub => ok_t3_2_1_p6 hp6 hlo hub)
    · exfalso; have h9 : 9 ∣ 2456 * powSum 3 3 * powSum 19 2 * powSum 31 2 := ⟨4129714880, by simp only [powSum]⟩
      exact hnot9_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h9 _) _)
    · have hw : 3 ^ 3 * 7 * 17 ^ 2 * 19 ^ 2 * 31 ^ 3 = 587424330171 := by norm_num
      have hs : 2456 * powSum 3 3 * powSum 19 2 * powSum 31 3 = 1152227880960 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case (has3 := true) (w5 := 587424330171) (s5 := 1152227880960) (lo6 := 61) (ub6 := 153)
        hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8
        (by norm_num) (by norm_num) (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (fun hlo hub => ok_t3_2_3_p6 hp6 hlo hub)
    · have hw : 3 ^ 3 * 7 * 17 ^ 2 * 19 ^ 2 * 31 ^ 4 = 18210154235301 := by norm_num
      have hs : 2456 * powSum 3 3 * powSum 19 2 * powSum 31 4 = 35719101739200 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case (has3 := true) (w5 := 18210154235301) (s5 := 35719101739200) (lo6 := 61) (ub6 := 153)
        hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8
        (by norm_num) (by norm_num) (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (fun hlo hub => ok_t3_2_4_p6 hp6 hlo hub)
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 17499958220124261 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 3 * 7 * 17 ^ 2 * 19 ^ 2 * 31 ^ 6 = 17499958220124261 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 ^ 3 * 7 * 17 ^ 2 * 19 ^ 3 * 31 ^ 1 = 11614008609 := by norm_num
      have hs : 2456 * powSum 3 3 * powSum 19 3 * powSum 31 1 = 22760243200 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case (has3 := false) (w5 := 11614008609) (s5 := 22760243200) (lo6 := 61) (ub6 := 146)
        hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8
        (by norm_num) (by norm_num) (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (fun hlo hub => ok_t3_3_1_p6 hp6 hlo hub)
    · have hw : 3 ^ 3 * 7 * 17 ^ 2 * 19 ^ 3 * 31 ^ 2 = 360034266879 := by norm_num
      have hs : 2456 * powSum 3 3 * powSum 19 3 * powSum 31 2 = 706278796800 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case (has3 := true) (w5 := 360034266879) (s5 := 706278796800) (lo6 := 61) (ub6 := 154)
        hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8
        (by norm_num) (by norm_num) (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (fun hlo hub => ok_t3_3_2_p6 hp6 hlo hub)
    · have hw : 3 ^ 3 * 7 * 17 ^ 2 * 19 ^ 3 * 31 ^ 3 = 11161062273249 := by norm_num
      have hs : 2456 * powSum 3 3 * powSum 19 3 * powSum 31 3 = 21895353958400 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case (has3 := false) (w5 := 11161062273249) (s5 := 21895353958400) (lo6 := 61) (ub6 := 154)
        hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8
        (by norm_num) (by norm_num) (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (fun hlo hub => ok_t3_3_3_p6 hp6 hlo hub)
    · have hw : 3 ^ 3 * 7 * 17 ^ 2 * 19 ^ 3 * 31 ^ 4 = 345992930470719 := by norm_num
      have hs : 2456 * powSum 3 3 * powSum 19 3 * powSum 31 4 = 678756683968000 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case (has3 := false) (w5 := 345992930470719) (s5 := 678756683968000) (lo6 := 61) (ub6 := 154)
        hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8
        (by norm_num) (by norm_num) (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (fun hlo hub => ok_t3_3_4_p6 hp6 hlo hub)
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 332499206182360959 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 3 * 7 * 17 ^ 2 * 19 ^ 3 * 31 ^ 6 = 332499206182360959 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 ^ 3 * 7 * 17 ^ 2 * 19 ^ 4 * 31 ^ 1 = 220666163571 := by norm_num
      have hs : 2456 * powSum 3 3 * powSum 19 4 * powSum 31 1 = 432447764480 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case (has3 := false) (w5 := 220666163571) (s5 := 432447764480) (lo6 := 61) (ub6 := 147)
        hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8
        (by norm_num) (by norm_num) (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (fun hlo hub => ok_t3_4_1_p6 hp6 hlo hub)
    · have hw : 3 ^ 3 * 7 * 17 ^ 2 * 19 ^ 4 * 31 ^ 2 = 6840651070701 := by norm_num
      have hs : 2456 * powSum 3 3 * powSum 19 4 * powSum 31 2 = 13419394691520 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case (has3 := true) (w5 := 6840651070701) (s5 := 13419394691520) (lo6 := 61) (ub6 := 154)
        hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8
        (by norm_num) (by norm_num) (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (fun hlo hub => ok_t3_4_2_p6 hp6 hlo hub)
    · have hw : 3 ^ 3 * 7 * 17 ^ 2 * 19 ^ 4 * 31 ^ 3 = 212060183191731 := by norm_num
      have hs : 2456 * powSum 3 3 * powSum 19 4 * powSum 31 3 = 416014749429760 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case (has3 := false) (w5 := 212060183191731) (s5 := 416014749429760) (lo6 := 61) (ub6 := 154)
        hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8
        (by norm_num) (by norm_num) (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (fun hlo hub => ok_t3_4_3_p6 hp6 hlo hub)
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 6573865678943661 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 3 * 7 * 17 ^ 2 * 19 ^ 4 * 31 ^ 4 = 6573865678943661 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 6317484917464858221 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 3 * 7 * 17 ^ 2 * 19 ^ 4 * 31 ^ 6 = 6317484917464858221 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 ^ 3 * 7 * 17 ^ 2 * 19 ^ 5 * 31 ^ 1 = 4192657107849 := by norm_num
      have hs : 2456 * powSum 3 3 * powSum 19 5 * powSum 31 1 = 8216510668800 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case (has3 := true) (w5 := 4192657107849) (s5 := 8216510668800) (lo6 := 61) (ub6 := 147)
        hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8
        (by norm_num) (by norm_num) (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (fun hlo hub => ok_t3_5_1_p6 hp6 hlo hub)
    · exfalso; have h9 : 9 ∣ 2456 * powSum 3 3 * powSum 19 5 * powSum 31 2 := ⟨28329844076800, by simp only [powSum]⟩
      exact hnot9_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h9 _) _)
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 4029143480642889 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 3 * 7 * 17 ^ 2 * 19 ^ 5 * 31 ^ 3 = 4029143480642889 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 124903447899929559 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 3 * 7 * 17 ^ 2 * 19 ^ 5 * 31 ^ 4 = 124903447899929559 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 120032213431832306199 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 3 * 7 * 17 ^ 2 * 19 ^ 5 * 31 ^ 6 = 120032213431832306199 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 ^ 3 * 7 * 17 ^ 2 * 19 ^ 6 * 31 ^ 1 = 79660485049131 := by norm_num
      have hs : 2456 * powSum 3 3 * powSum 19 6 * powSum 31 1 = 156113705850880 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case (has3 := false) (w5 := 79660485049131) (s5 := 156113705850880) (lo6 := 61) (ub6 := 147)
        hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8
        (by norm_num) (by norm_num) (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (fun hlo hub => ok_t3_6_1_p6 hp6 hlo hub)
    · have hw : 3 ^ 3 * 7 * 17 ^ 2 * 19 ^ 6 * 31 ^ 2 = 2469475036523061 := by norm_num
      have hs : 2456 * powSum 3 3 * powSum 19 6 * powSum 31 2 = 4844403434685120 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case (has3 := true) (w5 := 2469475036523061) (s5 := 4844403434685120) (lo6 := 61) (ub6 := 154)
        hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8
        (by norm_num) (by norm_num) (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (fun hlo hub => ok_t3_6_2_p6 hp6 hlo hub)
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 76553726132214891 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 3 * 7 * 17 ^ 2 * 19 ^ 6 * 31 ^ 3 = 76553726132214891 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 2373165510098661621 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 3 * 7 * 17 ^ 2 * 19 ^ 6 * 31 ^ 4 = 2373165510098661621 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 2280612055204813817781 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 3 * 7 * 17 ^ 2 * 19 ^ 6 * 31 ^ 6 = 2280612055204813817781 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])

lemma check_e3_4 {n e4 e5 p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 61 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (hp6_cap : p6 ≤ 128)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (he4_or : e4 = 1 ∨ e4 = 2 ∨ e4 = 3 ∨ e4 = 4 ∨ e4 = 5 ∨ e4 = 6) (he5_or : e5 = 1 ∨ e5 = 2 ∨ e5 = 3 ∨ e5 = 4 ∨ e5 = 6)
    (hn_eq : n = 3 ^ 4 * 7 * 17 ^ 2 * 19 ^ e4 * 31 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (hdef5 : 2456 * powSum 3 4 * powSum 19 e4 * powSum 31 e5 < 2 * (3 ^ 4 * 7 * 17 ^ 2 * 19 ^ e4 * 31 ^ e5))
    (hdef6 : 2456 * powSum 3 4 * powSum 19 e4 * powSum 31 e5 * powSum p6 e6 < 2 * (3 ^ 4 * 7 * 17 ^ 2 * 19 ^ e4 * 31 ^ e5 * p6 ^ e6))
    (hdef7 : 2456 * powSum 3 4 * powSum 19 e4 * powSum 31 e5 * powSum p6 e6 * powSum p7 e7 < 2 * (3 ^ 4 * 7 * 17 ^ 2 * 19 ^ e4 * 31 ^ e5 * p6 ^ e6 * p7 ^ e7))
    (hab_raw : 2 * (3 ^ 4 * 7 * 17 ^ 2 * 19 ^ e4 * 31 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 2456 * powSum 3 4 * powSum 19 e4 * powSum 31 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot9_s7 : ¬ 9 ∣ 2456 * powSum 3 4 * powSum 19 e4 * powSum 31 e5 * powSum p6 e6 * powSum p7 e7) :
    checkW7 (Nat.beq ((2456 * powSum 3 4 * powSum 19 e4 * powSum 31 e5 * powSum p6 e6 * powSum p7 e7) % 3) 0) p7
      (3 ^ 4 * 7 * 17 ^ 2 * 19 ^ e4 * 31 ^ e5 * p6 ^ e6 * p7 ^ e7)
      (2456 * powSum 3 4 * powSum 19 e4 * powSum 31 e5 * powSum p6 e6 * powSum p7 e7) = true := by
  rcases he4_or with rfl | rfl | rfl | rfl | rfl | rfl
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 ^ 4 * 7 * 17 ^ 2 * 19 ^ 1 * 31 ^ 1 = 96515307 := by norm_num
      have hs : 2456 * powSum 3 4 * powSum 19 1 * powSum 31 1 = 190192640 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := false) (w5 := 96515307) (s5 := 190192640) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t4_1_1_p6 hp6 hp6_lo hp6_cap)
    · have hw : 3 ^ 4 * 7 * 17 ^ 2 * 19 ^ 1 * 31 ^ 2 = 2991974517 := by norm_num
      have hs : 2456 * powSum 3 4 * powSum 19 1 * powSum 31 2 = 5901915360 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := true) (w5 := 2991974517) (s5 := 5901915360) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t4_1_2_p6 hp6 hp6_lo hp6_cap)
    · have hw : 3 ^ 4 * 7 * 17 ^ 2 * 19 ^ 1 * 31 ^ 3 = 92751210027 := by norm_num
      have hs : 2456 * powSum 3 4 * powSum 19 1 * powSum 31 3 = 182965319680 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := false) (w5 := 92751210027) (s5 := 182965319680) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t4_1_3_p6 hp6 hp6_lo hp6_cap)
    · have hw : 3 ^ 4 * 7 * 17 ^ 2 * 19 ^ 1 * 31 ^ 4 = 2875287510837 := by norm_num
      have hs : 2456 * powSum 3 4 * powSum 19 1 * powSum 31 4 = 5671930853600 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := false) (w5 := 2875287510837) (s5 := 5671930853600) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t4_1_4_p6 hp6 hp6_lo hp6_cap)
    · have hw : 3 ^ 4 * 7 * 17 ^ 2 * 19 ^ 1 * 31 ^ 6 = 2763151297914357 := by norm_num
      have hs : 2456 * powSum 3 4 * powSum 19 1 * powSum 31 6 = 5450725740502240 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := false) (w5 := 2763151297914357) (s5 := 5450725740502240) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t4_1_6_p6 hp6 hp6_lo hp6_cap)
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 ^ 4 * 7 * 17 ^ 2 * 19 ^ 2 * 31 ^ 1 = 1833790833 := by norm_num
      have hs : 2456 * powSum 3 4 * powSum 19 2 * powSum 31 1 = 3623169792 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := true) (w5 := 1833790833) (s5 := 3623169792) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t4_2_1_p6 hp6 hp6_lo hp6_cap)
    · exfalso; have h9 : 9 ∣ 2456 * powSum 3 4 * powSum 19 2 * powSum 31 2 := ⟨12492387512, by simp only [powSum]⟩
      exact hnot9_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h9 _) _)
    · have hw : 3 ^ 4 * 7 * 17 ^ 2 * 19 ^ 2 * 31 ^ 3 = 1762272990513 := by norm_num
      have hs : 2456 * powSum 3 4 * powSum 19 2 * powSum 31 3 = 3485489339904 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := true) (w5 := 1762272990513) (s5 := 3485489339904) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t4_2_3_p6 hp6 hp6_lo hp6_cap)
    · have hw : 3 ^ 4 * 7 * 17 ^ 2 * 19 ^ 2 * 31 ^ 4 = 54630462705903 := by norm_num
      have hs : 2456 * powSum 3 4 * powSum 19 2 * powSum 31 4 = 108050282761080 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := true) (w5 := 54630462705903) (s5 := 108050282761080) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t4_2_4_p6 hp6 hp6_lo hp6_cap)
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 52499874660372783 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 4 * 7 * 17 ^ 2 * 19 ^ 2 * 31 ^ 6 = 52499874660372783 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 ^ 4 * 7 * 17 ^ 2 * 19 ^ 3 * 31 ^ 1 = 34842025827 := by norm_num
      have hs : 2456 * powSum 3 4 * powSum 19 3 * powSum 31 1 = 68849735680 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := false) (w5 := 34842025827) (s5 := 68849735680) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t4_3_1_p6 hp6 hp6_lo hp6_cap)
    · have hw : 3 ^ 4 * 7 * 17 ^ 2 * 19 ^ 3 * 31 ^ 2 = 1080102800637 := by norm_num
      have hs : 2456 * powSum 3 4 * powSum 19 3 * powSum 31 2 = 2136493360320 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := true) (w5 := 1080102800637) (s5 := 2136493360320) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t4_3_2_p6 hp6 hp6_lo hp6_cap)
    · have hw : 3 ^ 4 * 7 * 17 ^ 2 * 19 ^ 3 * 31 ^ 3 = 33483186819747 := by norm_num
      have hs : 2456 * powSum 3 4 * powSum 19 3 * powSum 31 3 = 66233445724160 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := false) (w5 := 33483186819747) (s5 := 66233445724160) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t4_3_3_p6 hp6 hp6_lo hp6_cap)
    · have hw : 3 ^ 4 * 7 * 17 ^ 2 * 19 ^ 3 * 31 ^ 4 = 1037978791412157 := by norm_num
      have hs : 2456 * powSum 3 4 * powSum 19 3 * powSum 31 4 = 2053238969003200 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := false) (w5 := 1037978791412157) (s5 := 2053238969003200) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t4_3_4_p6 hp6 hp6_lo hp6_cap)
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 997497618547082877 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 4 * 7 * 17 ^ 2 * 19 ^ 3 * 31 ^ 6 = 997497618547082877 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 ^ 4 * 7 * 17 ^ 2 * 19 ^ 4 * 31 ^ 1 = 661998490713 := by norm_num
      have hs : 2456 * powSum 3 4 * powSum 19 4 * powSum 31 1 = 1308154487552 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := false) (w5 := 661998490713) (s5 := 1308154487552) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t4_4_1_p6 hp6 hp6_lo hp6_cap)
    · have hw : 3 ^ 4 * 7 * 17 ^ 2 * 19 ^ 4 * 31 ^ 2 = 20521953212103 := by norm_num
      have hs : 2456 * powSum 3 4 * powSum 19 4 * powSum 31 2 = 40593668941848 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := true) (w5 := 20521953212103) (s5 := 40593668941848) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t4_4_2_p6 hp6 hp6_lo hp6_cap)
    · have hw : 3 ^ 4 * 7 * 17 ^ 2 * 19 ^ 4 * 31 ^ 3 = 636180549575193 := by norm_num
      have hs : 2456 * powSum 3 4 * powSum 19 4 * powSum 31 3 = 1258444617025024 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := false) (w5 := 636180549575193) (s5 := 1258444617025024) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t4_4_3_p6 hp6 hp6_lo hp6_cap)
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 19721597036830983 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 4 * 7 * 17 ^ 2 * 19 ^ 4 * 31 ^ 4 = 19721597036830983 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 18952454752394574663 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 4 * 7 * 17 ^ 2 * 19 ^ 4 * 31 ^ 6 = 18952454752394574663 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 ^ 4 * 7 * 17 ^ 2 * 19 ^ 5 * 31 ^ 1 = 12577971323547 := by norm_num
      have hs : 2456 * powSum 3 4 * powSum 19 5 * powSum 31 1 = 24854944773120 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := true) (w5 := 12577971323547) (s5 := 24854944773120) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t4_5_1_p6 hp6 hp6_lo hp6_cap)
    · exfalso; have h9 : 9 ∣ 2456 * powSum 3 4 * powSum 19 5 * powSum 31 2 := ⟨85697778332320, by simp only [powSum]⟩
      exact hnot9_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h9 _) _)
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 12087430441928667 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 4 * 7 * 17 ^ 2 * 19 ^ 5 * 31 ^ 3 = 12087430441928667 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 374710343699788677 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 4 * 7 * 17 ^ 2 * 19 ^ 5 * 31 ^ 4 = 374710343699788677 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 360096640295496918597 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 4 * 7 * 17 ^ 2 * 19 ^ 5 * 31 ^ 6 = 360096640295496918597 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 ^ 4 * 7 * 17 ^ 2 * 19 ^ 6 * 31 ^ 1 = 238981455147393 := by norm_num
      have hs : 2456 * powSum 3 4 * powSum 19 6 * powSum 31 1 = 472243960198912 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := false) (w5 := 238981455147393) (s5 := 472243960198912) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t4_6_1_p6 hp6 hp6_lo hp6_cap)
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 7408425109569183 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 4 * 7 * 17 ^ 2 * 19 ^ 6 * 31 ^ 2 = 7408425109569183 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 229661178396644673 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 4 * 7 * 17 ^ 2 * 19 ^ 6 * 31 ^ 3 = 229661178396644673 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 7119496530295984863 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 4 * 7 * 17 ^ 2 * 19 ^ 6 * 31 ^ 4 = 7119496530295984863 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 6841836165614441453343 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 4 * 7 * 17 ^ 2 * 19 ^ 6 * 31 ^ 6 = 6841836165614441453343 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])

lemma check_e3_5 {n e4 e5 p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 61 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (hp6_cap : p6 ≤ 128)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (he4_or : e4 = 1 ∨ e4 = 2 ∨ e4 = 3 ∨ e4 = 4 ∨ e4 = 5 ∨ e4 = 6) (he5_or : e5 = 1 ∨ e5 = 2 ∨ e5 = 3 ∨ e5 = 4 ∨ e5 = 6)
    (hn_eq : n = 3 ^ 5 * 7 * 17 ^ 2 * 19 ^ e4 * 31 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (hdef5 : 2456 * powSum 3 5 * powSum 19 e4 * powSum 31 e5 < 2 * (3 ^ 5 * 7 * 17 ^ 2 * 19 ^ e4 * 31 ^ e5))
    (hdef6 : 2456 * powSum 3 5 * powSum 19 e4 * powSum 31 e5 * powSum p6 e6 < 2 * (3 ^ 5 * 7 * 17 ^ 2 * 19 ^ e4 * 31 ^ e5 * p6 ^ e6))
    (hdef7 : 2456 * powSum 3 5 * powSum 19 e4 * powSum 31 e5 * powSum p6 e6 * powSum p7 e7 < 2 * (3 ^ 5 * 7 * 17 ^ 2 * 19 ^ e4 * 31 ^ e5 * p6 ^ e6 * p7 ^ e7))
    (hab_raw : 2 * (3 ^ 5 * 7 * 17 ^ 2 * 19 ^ e4 * 31 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 2456 * powSum 3 5 * powSum 19 e4 * powSum 31 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot9_s7 : ¬ 9 ∣ 2456 * powSum 3 5 * powSum 19 e4 * powSum 31 e5 * powSum p6 e6 * powSum p7 e7) :
    checkW7 (Nat.beq ((2456 * powSum 3 5 * powSum 19 e4 * powSum 31 e5 * powSum p6 e6 * powSum p7 e7) % 3) 0) p7
      (3 ^ 5 * 7 * 17 ^ 2 * 19 ^ e4 * 31 ^ e5 * p6 ^ e6 * p7 ^ e7)
      (2456 * powSum 3 5 * powSum 19 e4 * powSum 31 e5 * powSum p6 e6 * powSum p7 e7) = true := by
  rcases he4_or with rfl | rfl | rfl | rfl | rfl | rfl
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 ^ 5 * 7 * 17 ^ 2 * 19 ^ 1 * 31 ^ 1 = 289545921 := by norm_num
      have hs : 2456 * powSum 3 5 * powSum 19 1 * powSum 31 1 = 572149760 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := false) (w5 := 289545921) (s5 := 572149760) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t5_1_1_p6 hp6 hp6_lo hp6_cap)
    · have hw : 3 ^ 5 * 7 * 17 ^ 2 * 19 ^ 1 * 31 ^ 2 = 8975923551 := by norm_num
      have hs : 2456 * powSum 3 5 * powSum 19 1 * powSum 31 2 = 17754522240 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := true) (w5 := 8975923551) (s5 := 17754522240) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t5_1_2_p6 hp6 hp6_lo hp6_cap)
    · have hw : 3 ^ 5 * 7 * 17 ^ 2 * 19 ^ 1 * 31 ^ 3 = 278253630081 := by norm_num
      have hs : 2456 * powSum 3 5 * powSum 19 1 * powSum 31 3 = 550408069120 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := false) (w5 := 278253630081) (s5 := 550408069120) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t5_1_3_p6 hp6 hp6_lo hp6_cap)
    · have hw : 3 ^ 5 * 7 * 17 ^ 2 * 19 ^ 1 * 31 ^ 4 = 8625862532511 := by norm_num
      have hs : 2456 * powSum 3 5 * powSum 19 1 * powSum 31 4 = 17062668022400 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := false) (w5 := 8625862532511) (s5 := 17062668022400) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t5_1_4_p6 hp6 hp6_lo hp6_cap)
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 8289453893743071 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 5 * 7 * 17 ^ 2 * 19 ^ 1 * 31 ^ 6 = 8289453893743071 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 ^ 5 * 7 * 17 ^ 2 * 19 ^ 2 * 31 ^ 1 = 5501372499 := by norm_num
      have hs : 2456 * powSum 3 5 * powSum 19 2 * powSum 31 1 = 10899452928 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := true) (w5 := 5501372499) (s5 := 10899452928) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t5_2_1_p6 hp6 hp6_lo hp6_cap)
    · exfalso; have h9 : 9 ∣ 2456 * powSum 3 5 * powSum 19 2 * powSum 31 2 := ⟨37580405408, by simp only [powSum]⟩
      exact hnot9_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h9 _) _)
    · have hw : 3 ^ 5 * 7 * 17 ^ 2 * 19 ^ 2 * 31 ^ 3 = 5286818971539 := by norm_num
      have hs : 2456 * powSum 3 5 * powSum 19 2 * powSum 31 3 = 10485273716736 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := true) (w5 := 5286818971539) (s5 := 10485273716736) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t5_2_3_p6 hp6 hp6_lo hp6_cap)
    · have hw : 3 ^ 5 * 7 * 17 ^ 2 * 19 ^ 2 * 31 ^ 4 = 163891388117709 := by norm_num
      have hs : 2456 * powSum 3 5 * powSum 19 2 * powSum 31 4 = 325043825826720 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := true) (w5 := 163891388117709) (s5 := 325043825826720) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t5_2_4_p6 hp6 hp6_lo hp6_cap)
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 157499623981118349 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 5 * 7 * 17 ^ 2 * 19 ^ 2 * 31 ^ 6 = 157499623981118349 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 ^ 5 * 7 * 17 ^ 2 * 19 ^ 3 * 31 ^ 1 = 104526077481 := by norm_num
      have hs : 2456 * powSum 3 5 * powSum 19 3 * powSum 31 1 = 207118213120 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := false) (w5 := 104526077481) (s5 := 207118213120) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t5_3_1_p6 hp6 hp6_lo hp6_cap)
    · have hw : 3 ^ 5 * 7 * 17 ^ 2 * 19 ^ 3 * 31 ^ 2 = 3240308401911 := by norm_num
      have hs : 2456 * powSum 3 5 * powSum 19 3 * powSum 31 2 = 6427137050880 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := true) (w5 := 3240308401911) (s5 := 6427137050880) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t5_3_2_p6 hp6 hp6_lo hp6_cap)
    · have hw : 3 ^ 5 * 7 * 17 ^ 2 * 19 ^ 3 * 31 ^ 3 = 100449560459241 := by norm_num
      have hs : 2456 * powSum 3 5 * powSum 19 3 * powSum 31 3 = 199247721021440 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := false) (w5 := 100449560459241) (s5 := 199247721021440) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t5_3_3_p6 hp6 hp6_lo hp6_cap)
    · have hw : 3 ^ 5 * 7 * 17 ^ 2 * 19 ^ 3 * 31 ^ 4 = 3113936374236471 := by norm_num
      have hs : 2456 * powSum 3 5 * powSum 19 3 * powSum 31 4 = 6176685824108800 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := false) (w5 := 3113936374236471) (s5 := 6176685824108800) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t5_3_4_p6 hp6 hp6_lo hp6_cap)
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 2992492855641248631 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 5 * 7 * 17 ^ 2 * 19 ^ 3 * 31 ^ 6 = 2992492855641248631 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 ^ 5 * 7 * 17 ^ 2 * 19 ^ 4 * 31 ^ 1 = 1985995472139 := by norm_num
      have hs : 2456 * powSum 3 5 * powSum 19 4 * powSum 31 1 = 3935274656768 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := false) (w5 := 1985995472139) (s5 := 3935274656768) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t5_4_1_p6 hp6 hp6_lo hp6_cap)
    · have hw : 3 ^ 5 * 7 * 17 ^ 2 * 19 ^ 4 * 31 ^ 2 = 61565859636309 := by norm_num
      have hs : 2456 * powSum 3 5 * powSum 19 4 * powSum 31 2 = 122116491692832 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := true) (w5 := 61565859636309) (s5 := 122116491692832) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t5_4_2_p6 hp6 hp6_lo hp6_cap)
    · have hw : 3 ^ 5 * 7 * 17 ^ 2 * 19 ^ 4 * 31 ^ 3 = 1908541648725579 := by norm_num
      have hs : 2456 * powSum 3 5 * powSum 19 4 * powSum 31 3 = 3785734219810816 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := false) (w5 := 1908541648725579) (s5 := 3785734219810816) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t5_4_3_p6 hp6 hp6_lo hp6_cap)
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 59164791110492949 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 5 * 7 * 17 ^ 2 * 19 ^ 4 * 31 ^ 4 = 59164791110492949 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 56857364257183723989 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 5 * 7 * 17 ^ 2 * 19 ^ 4 * 31 ^ 6 = 56857364257183723989 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 ^ 5 * 7 * 17 ^ 2 * 19 ^ 5 * 31 ^ 1 = 37733913970641 := by norm_num
      have hs : 2456 * powSum 3 5 * powSum 19 5 * powSum 31 1 = 74770247086080 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := true) (w5 := 37733913970641) (s5 := 74770247086080) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t5_5_1_p6 hp6 hp6_lo hp6_cap)
    · exfalso; have h9 : 9 ∣ 2456 * powSum 3 5 * powSum 19 5 * powSum 31 2 := ⟨257801581098880, by simp only [powSum]⟩
      exact hnot9_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h9 _) _)
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 36262291325786001 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 5 * 7 * 17 ^ 2 * 19 ^ 5 * 31 ^ 3 = 36262291325786001 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 1124131031099366031 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 5 * 7 * 17 ^ 2 * 19 ^ 5 * 31 ^ 4 = 1124131031099366031 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 1080289920886490755791 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 5 * 7 * 17 ^ 2 * 19 ^ 5 * 31 ^ 6 = 1080289920886490755791 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 ^ 5 * 7 * 17 ^ 2 * 19 ^ 6 * 31 ^ 1 = 716944365442179 := by norm_num
      have hs : 2456 * powSum 3 5 * powSum 19 6 * powSum 31 1 = 1420634723243008 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := false) (w5 := 716944365442179) (s5 := 1420634723243008) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t5_6_1_p6 hp6 hp6_lo hp6_cap)
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 22225275328707549 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 5 * 7 * 17 ^ 2 * 19 ^ 6 * 31 ^ 2 = 22225275328707549 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 688983535189934019 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 5 * 7 * 17 ^ 2 * 19 ^ 6 * 31 ^ 3 = 688983535189934019 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 21358489590887954589 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 5 * 7 * 17 ^ 2 * 19 ^ 6 * 31 ^ 4 = 21358489590887954589 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 20525508496843324360029 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 5 * 7 * 17 ^ 2 * 19 ^ 6 * 31 ^ 6 = 20525508496843324360029 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])

lemma check_e3_6 {n e4 e5 p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 61 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (hp6_cap : p6 ≤ 128)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (he4_or : e4 = 1 ∨ e4 = 2 ∨ e4 = 3 ∨ e4 = 4 ∨ e4 = 5 ∨ e4 = 6) (he5_or : e5 = 1 ∨ e5 = 2 ∨ e5 = 3 ∨ e5 = 4 ∨ e5 = 6)
    (hn_eq : n = 3 ^ 6 * 7 * 17 ^ 2 * 19 ^ e4 * 31 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (hdef5 : 2456 * powSum 3 6 * powSum 19 e4 * powSum 31 e5 < 2 * (3 ^ 6 * 7 * 17 ^ 2 * 19 ^ e4 * 31 ^ e5))
    (hdef6 : 2456 * powSum 3 6 * powSum 19 e4 * powSum 31 e5 * powSum p6 e6 < 2 * (3 ^ 6 * 7 * 17 ^ 2 * 19 ^ e4 * 31 ^ e5 * p6 ^ e6))
    (hdef7 : 2456 * powSum 3 6 * powSum 19 e4 * powSum 31 e5 * powSum p6 e6 * powSum p7 e7 < 2 * (3 ^ 6 * 7 * 17 ^ 2 * 19 ^ e4 * 31 ^ e5 * p6 ^ e6 * p7 ^ e7))
    (hab_raw : 2 * (3 ^ 6 * 7 * 17 ^ 2 * 19 ^ e4 * 31 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 2456 * powSum 3 6 * powSum 19 e4 * powSum 31 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot9_s7 : ¬ 9 ∣ 2456 * powSum 3 6 * powSum 19 e4 * powSum 31 e5 * powSum p6 e6 * powSum p7 e7) :
    checkW7 (Nat.beq ((2456 * powSum 3 6 * powSum 19 e4 * powSum 31 e5 * powSum p6 e6 * powSum p7 e7) % 3) 0) p7
      (3 ^ 6 * 7 * 17 ^ 2 * 19 ^ e4 * 31 ^ e5 * p6 ^ e6 * p7 ^ e7)
      (2456 * powSum 3 6 * powSum 19 e4 * powSum 31 e5 * powSum p6 e6 * powSum p7 e7) = true := by
  rcases he4_or with rfl | rfl | rfl | rfl | rfl | rfl
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 ^ 6 * 7 * 17 ^ 2 * 19 ^ 1 * 31 ^ 1 = 868637763 := by norm_num
      have hs : 2456 * powSum 3 6 * powSum 19 1 * powSum 31 1 = 1718021120 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := false) (w5 := 868637763) (s5 := 1718021120) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t6_1_1_p6 hp6 hp6_lo hp6_cap)
    · have hw : 3 ^ 6 * 7 * 17 ^ 2 * 19 ^ 1 * 31 ^ 2 = 26927770653 := by norm_num
      have hs : 2456 * powSum 3 6 * powSum 19 1 * powSum 31 2 = 53312342880 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := true) (w5 := 26927770653) (s5 := 53312342880) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t6_1_2_p6 hp6 hp6_lo hp6_cap)
    · have hw : 3 ^ 6 * 7 * 17 ^ 2 * 19 ^ 1 * 31 ^ 3 = 834760890243 := by norm_num
      have hs : 2456 * powSum 3 6 * powSum 19 1 * powSum 31 3 = 1652736317440 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := false) (w5 := 834760890243) (s5 := 1652736317440) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t6_1_3_p6 hp6 hp6_lo hp6_cap)
    · have hw : 3 ^ 6 * 7 * 17 ^ 2 * 19 ^ 1 * 31 ^ 4 = 25877587597533 := by norm_num
      have hs : 2456 * powSum 3 6 * powSum 19 1 * powSum 31 4 = 51234879528800 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := false) (w5 := 25877587597533) (s5 := 51234879528800) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t6_1_4_p6 hp6 hp6_lo hp6_cap)
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 24868361681229213 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 6 * 7 * 17 ^ 2 * 19 ^ 1 * 31 ^ 6 = 24868361681229213 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 ^ 6 * 7 * 17 ^ 2 * 19 ^ 2 * 31 ^ 1 = 16504117497 := by norm_num
      have hs : 2456 * powSum 3 6 * powSum 19 2 * powSum 31 1 = 32728302336 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := true) (w5 := 16504117497) (s5 := 32728302336) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t6_2_1_p6 hp6 hp6_lo hp6_cap)
    · exfalso; have h9 : 9 ∣ 2456 * powSum 3 6 * powSum 19 2 * powSum 31 2 := ⟨112844459096, by simp only [powSum]⟩
      exact hnot9_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h9 _) _)
    · have hw : 3 ^ 6 * 7 * 17 ^ 2 * 19 ^ 2 * 31 ^ 3 = 15860456914617 := by norm_num
      have hs : 2456 * powSum 3 6 * powSum 19 2 * powSum 31 3 = 31484626847232 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := true) (w5 := 15860456914617) (s5 := 31484626847232) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t6_2_3_p6 hp6 hp6_lo hp6_cap)
    · have hw : 3 ^ 6 * 7 * 17 ^ 2 * 19 ^ 2 * 31 ^ 4 = 491674164353127 := by norm_num
      have hs : 2456 * powSum 3 6 * powSum 19 2 * powSum 31 4 = 976024455023640 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := true) (w5 := 491674164353127) (s5 := 976024455023640) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t6_2_4_p6 hp6 hp6_lo hp6_cap)
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 472498871943355047 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 6 * 7 * 17 ^ 2 * 19 ^ 2 * 31 ^ 6 = 472498871943355047 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 ^ 6 * 7 * 17 ^ 2 * 19 ^ 3 * 31 ^ 1 = 313578232443 := by norm_num
      have hs : 2456 * powSum 3 6 * powSum 19 3 * powSum 31 1 = 621923645440 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := false) (w5 := 313578232443) (s5 := 621923645440) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t6_3_1_p6 hp6 hp6_lo hp6_cap)
    · have hw : 3 ^ 6 * 7 * 17 ^ 2 * 19 ^ 3 * 31 ^ 2 = 9720925205733 := by norm_num
      have hs : 2456 * powSum 3 6 * powSum 19 3 * powSum 31 2 = 19299068122560 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := true) (w5 := 9720925205733) (s5 := 19299068122560) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t6_3_2_p6 hp6 hp6_lo hp6_cap)
    · have hw : 3 ^ 6 * 7 * 17 ^ 2 * 19 ^ 3 * 31 ^ 3 = 301348681377723 := by norm_num
      have hs : 2456 * powSum 3 6 * powSum 19 3 * powSum 31 3 = 598290546913280 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := false) (w5 := 301348681377723) (s5 := 598290546913280) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t6_3_3_p6 hp6 hp6_lo hp6_cap)
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 9341809122709413 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 6 * 7 * 17 ^ 2 * 19 ^ 3 * 31 ^ 4 = 9341809122709413 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 8977478566923745893 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 6 * 7 * 17 ^ 2 * 19 ^ 3 * 31 ^ 6 = 8977478566923745893 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 ^ 6 * 7 * 17 ^ 2 * 19 ^ 4 * 31 ^ 1 = 5957986416417 := by norm_num
      have hs : 2456 * powSum 3 6 * powSum 19 4 * powSum 31 1 = 11816635164416 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := false) (w5 := 5957986416417) (s5 := 11816635164416) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t6_4_1_p6 hp6 hp6_lo hp6_cap)
    · have hw : 3 ^ 6 * 7 * 17 ^ 2 * 19 ^ 4 * 31 ^ 2 = 184697578908927 := by norm_num
      have hs : 2456 * powSum 3 6 * powSum 19 4 * powSum 31 2 = 366684959945784 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := true) (w5 := 184697578908927) (s5 := 366684959945784) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t6_4_2_p6 hp6 hp6_lo hp6_cap)
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 5725624946176737 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 6 * 7 * 17 ^ 2 * 19 ^ 4 * 31 ^ 3 = 5725624946176737 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 177494373331478847 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 6 * 7 * 17 ^ 2 * 19 ^ 4 * 31 ^ 4 = 177494373331478847 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 170572092771551171967 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 6 * 7 * 17 ^ 2 * 19 ^ 4 * 31 ^ 6 = 170572092771551171967 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 ^ 6 * 7 * 17 ^ 2 * 19 ^ 5 * 31 ^ 1 = 113201741911923 := by norm_num
      have hs : 2456 * powSum 3 6 * powSum 19 5 * powSum 31 1 = 224516154024960 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := true) (w5 := 113201741911923) (s5 := 224516154024960) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t6_5_1_p6 hp6 hp6_lo hp6_cap)
    · exfalso; have h9 : 9 ∣ 2456 * powSum 3 6 * powSum 19 5 * powSum 31 2 := ⟨774112989398560, by simp only [powSum]⟩
      exact hnot9_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h9 _) _)
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 108786873977358003 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 6 * 7 * 17 ^ 2 * 19 ^ 5 * 31 ^ 3 = 108786873977358003 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 3372393093298098093 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 6 * 7 * 17 ^ 2 * 19 ^ 5 * 31 ^ 4 = 3372393093298098093 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 3240869762659472267373 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 6 * 7 * 17 ^ 2 * 19 ^ 5 * 31 ^ 6 = 3240869762659472267373 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 ^ 6 * 7 * 17 ^ 2 * 19 ^ 6 * 31 ^ 1 = 2150833096326537 := by norm_num
      have hs : 2456 * powSum 3 6 * powSum 19 6 * powSum 31 1 = 4265807012375296 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := false) (w5 := 2150833096326537) (s5 := 4265807012375296) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t6_6_1_p6 hp6 hp6_lo hp6_cap)
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 66675825986122647 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 6 * 7 * 17 ^ 2 * 19 ^ 6 * 31 ^ 2 = 66675825986122647 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 2066950605569802057 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 6 * 7 * 17 ^ 2 * 19 ^ 6 * 31 ^ 3 = 2066950605569802057 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 64075468772663863767 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 6 * 7 * 17 ^ 2 * 19 ^ 6 * 31 ^ 4 = 64075468772663863767 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 61576525490529973080087 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 6 * 7 * 17 ^ 2 * 19 ^ 6 * 31 ^ 6 = 61576525490529973080087 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])

lemma check_e3_7 {n e4 e5 p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 61 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (hp6_cap : p6 ≤ 128)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (he4_or : e4 = 1 ∨ e4 = 2 ∨ e4 = 3 ∨ e4 = 4 ∨ e4 = 5 ∨ e4 = 6) (he5_or : e5 = 1 ∨ e5 = 2 ∨ e5 = 3 ∨ e5 = 4 ∨ e5 = 6)
    (hn_eq : n = 3 ^ 7 * 7 * 17 ^ 2 * 19 ^ e4 * 31 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (hdef5 : 2456 * powSum 3 7 * powSum 19 e4 * powSum 31 e5 < 2 * (3 ^ 7 * 7 * 17 ^ 2 * 19 ^ e4 * 31 ^ e5))
    (hdef6 : 2456 * powSum 3 7 * powSum 19 e4 * powSum 31 e5 * powSum p6 e6 < 2 * (3 ^ 7 * 7 * 17 ^ 2 * 19 ^ e4 * 31 ^ e5 * p6 ^ e6))
    (hdef7 : 2456 * powSum 3 7 * powSum 19 e4 * powSum 31 e5 * powSum p6 e6 * powSum p7 e7 < 2 * (3 ^ 7 * 7 * 17 ^ 2 * 19 ^ e4 * 31 ^ e5 * p6 ^ e6 * p7 ^ e7))
    (hab_raw : 2 * (3 ^ 7 * 7 * 17 ^ 2 * 19 ^ e4 * 31 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 2456 * powSum 3 7 * powSum 19 e4 * powSum 31 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot9_s7 : ¬ 9 ∣ 2456 * powSum 3 7 * powSum 19 e4 * powSum 31 e5 * powSum p6 e6 * powSum p7 e7) :
    checkW7 (Nat.beq ((2456 * powSum 3 7 * powSum 19 e4 * powSum 31 e5 * powSum p6 e6 * powSum p7 e7) % 3) 0) p7
      (3 ^ 7 * 7 * 17 ^ 2 * 19 ^ e4 * 31 ^ e5 * p6 ^ e6 * p7 ^ e7)
      (2456 * powSum 3 7 * powSum 19 e4 * powSum 31 e5 * powSum p6 e6 * powSum p7 e7) = true := by
  rcases he4_or with rfl | rfl | rfl | rfl | rfl | rfl
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 ^ 7 * 7 * 17 ^ 2 * 19 ^ 1 * 31 ^ 1 = 2605913289 := by norm_num
      have hs : 2456 * powSum 3 7 * powSum 19 1 * powSum 31 1 = 5155635200 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := false) (w5 := 2605913289) (s5 := 5155635200) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t7_1_1_p6 hp6 hp6_lo hp6_cap)
    · have hw : 3 ^ 7 * 7 * 17 ^ 2 * 19 ^ 1 * 31 ^ 2 = 80783311959 := by norm_num
      have hs : 2456 * powSum 3 7 * powSum 19 1 * powSum 31 2 = 159985804800 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := true) (w5 := 80783311959) (s5 := 159985804800) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t7_1_2_p6 hp6 hp6_lo hp6_cap)
    · have hw : 3 ^ 7 * 7 * 17 ^ 2 * 19 ^ 1 * 31 ^ 3 = 2504282670729 := by norm_num
      have hs : 2456 * powSum 3 7 * powSum 19 1 * powSum 31 3 = 4959721062400 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := false) (w5 := 2504282670729) (s5 := 4959721062400) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t7_1_3_p6 hp6 hp6_lo hp6_cap)
    · have hw : 3 ^ 7 * 7 * 17 ^ 2 * 19 ^ 1 * 31 ^ 4 = 77632762792599 := by norm_num
      have hs : 2456 * powSum 3 7 * powSum 19 1 * powSum 31 4 = 153751514048000 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := false) (w5 := 77632762792599) (s5 := 153751514048000) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t7_1_4_p6 hp6 hp6_lo hp6_cap)
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 74605085043687639 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 7 * 7 * 17 ^ 2 * 19 ^ 1 * 31 ^ 6 = 74605085043687639 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 ^ 7 * 7 * 17 ^ 2 * 19 ^ 2 * 31 ^ 1 = 49512352491 := by norm_num
      have hs : 2456 * powSum 3 7 * powSum 19 2 * powSum 31 1 = 98214850560 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := true) (w5 := 49512352491) (s5 := 98214850560) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t7_2_1_p6 hp6 hp6_lo hp6_cap)
    · exfalso; have h9 : 9 ∣ 2456 * powSum 3 7 * powSum 19 2 * powSum 31 2 := ⟨338636620160, by simp only [powSum]⟩
      exact hnot9_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h9 _) _)
    · have hw : 3 ^ 7 * 7 * 17 ^ 2 * 19 ^ 2 * 31 ^ 3 = 47581370743851 := by norm_num
      have hs : 2456 * powSum 3 7 * powSum 19 2 * powSum 31 3 = 94482686238720 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := true) (w5 := 47581370743851) (s5 := 94482686238720) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t7_2_3_p6 hp6 hp6_lo hp6_cap)
    · have hw : 3 ^ 7 * 7 * 17 ^ 2 * 19 ^ 2 * 31 ^ 4 = 1475022493059381 := by norm_num
      have hs : 2456 * powSum 3 7 * powSum 19 2 * powSum 31 4 = 2928966342614400 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := true) (w5 := 1475022493059381) (s5 := 2928966342614400) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t7_2_4_p6 hp6 hp6_lo hp6_cap)
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 1417496615830065141 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 7 * 7 * 17 ^ 2 * 19 ^ 2 * 31 ^ 6 = 1417496615830065141 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 ^ 7 * 7 * 17 ^ 2 * 19 ^ 3 * 31 ^ 1 = 940734697329 := by norm_num
      have hs : 2456 * powSum 3 7 * powSum 19 3 * powSum 31 1 = 1866339942400 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := false) (w5 := 940734697329) (s5 := 1866339942400) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t7_3_1_p6 hp6 hp6_lo hp6_cap)
    · have hw : 3 ^ 7 * 7 * 17 ^ 2 * 19 ^ 3 * 31 ^ 2 = 29162775617199 := by norm_num
      have hs : 2456 * powSum 3 7 * powSum 19 3 * powSum 31 2 = 57914861337600 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := true) (w5 := 29162775617199) (s5 := 57914861337600) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t7_3_2_p6 hp6 hp6_lo hp6_cap)
    · have hw : 3 ^ 7 * 7 * 17 ^ 2 * 19 ^ 3 * 31 ^ 3 = 904046044133169 := by norm_num
      have hs : 2456 * powSum 3 7 * powSum 19 3 * powSum 31 3 = 1795419024588800 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := false) (w5 := 904046044133169) (s5 := 1795419024588800) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t7_3_3_p6 hp6 hp6_lo hp6_cap)
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 28025427368128239 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 7 * 7 * 17 ^ 2 * 19 ^ 3 * 31 ^ 4 = 28025427368128239 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 26932435700771237679 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 7 * 7 * 17 ^ 2 * 19 ^ 3 * 31 ^ 6 = 26932435700771237679 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 ^ 7 * 7 * 17 ^ 2 * 19 ^ 4 * 31 ^ 1 = 17873959249251 := by norm_num
      have hs : 2456 * powSum 3 7 * powSum 19 4 * powSum 31 1 = 35460716687360 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := false) (w5 := 17873959249251) (s5 := 35460716687360) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t7_4_1_p6 hp6 hp6_lo hp6_cap)
    · have hw : 3 ^ 7 * 7 * 17 ^ 2 * 19 ^ 4 * 31 ^ 2 = 554092736726781 := by norm_num
      have hs : 2456 * powSum 3 7 * powSum 19 4 * powSum 31 2 = 1100390364704640 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := true) (w5 := 554092736726781) (s5 := 1100390364704640) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t7_4_2_p6 hp6 hp6_lo hp6_cap)
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 17176874838530211 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 7 * 7 * 17 ^ 2 * 19 ^ 4 * 31 ^ 3 = 17176874838530211 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 532483119994436541 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 7 * 7 * 17 ^ 2 * 19 ^ 4 * 31 ^ 4 = 532483119994436541 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 511716278314653515901 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 7 * 7 * 17 ^ 2 * 19 ^ 4 * 31 ^ 6 = 511716278314653515901 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 ^ 7 * 7 * 17 ^ 2 * 19 ^ 5 * 31 ^ 1 = 339605225735769 := by norm_num
      have hs : 2456 * powSum 3 7 * powSum 19 5 * powSum 31 1 = 673753874841600 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := true) (w5 := 339605225735769) (s5 := 673753874841600) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t7_5_1_p6 hp6 hp6_lo hp6_cap)
    · exfalso; have h9 : 9 ∣ 2456 * powSum 3 7 * powSum 19 5 * powSum 31 2 := ⟨2323047214297600, by simp only [powSum]⟩
      exact hnot9_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h9 _) _)
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 326360621932074009 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 7 * 7 * 17 ^ 2 * 19 ^ 5 * 31 ^ 3 = 326360621932074009 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 10117179279894294279 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 7 * 7 * 17 ^ 2 * 19 ^ 5 * 31 ^ 4 = 10117179279894294279 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 9722609287978416802119 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 7 * 7 * 17 ^ 2 * 19 ^ 5 * 31 ^ 6 = 9722609287978416802119 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he5_ge : 1 ≤ e5 := by rcases he5_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h5 : 31 ^ 1 ≤ 31 ^ e5 := Nat.pow_le_pow_right (by decide : 0 < 31) he5_ge
    have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 6452499288979611 * 61 * 63 * 65 ≤ n := by
      rw [hn_eq]
      have hm : 6452499288979611 ≤ 3 ^ 7 * 7 * 17 ^ 2 * 19 ^ 6 * 31 ^ e5 := by
        rw [show 6452499288979611 = 3 ^ 7 * 7 * 17 ^ 2 * 19 ^ 6 * 31 ^ 1 by norm_num]
        exact Nat.mul_le_mul_left _ h5
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])

lemma check_e3_8 {n e4 e5 p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 61 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (hp6_cap : p6 ≤ 128)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (he4_or : e4 = 1 ∨ e4 = 2 ∨ e4 = 3 ∨ e4 = 4 ∨ e4 = 5 ∨ e4 = 6) (he5_or : e5 = 1 ∨ e5 = 2 ∨ e5 = 3 ∨ e5 = 4 ∨ e5 = 6)
    (hn_eq : n = 3 ^ 8 * 7 * 17 ^ 2 * 19 ^ e4 * 31 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (hdef5 : 2456 * powSum 3 8 * powSum 19 e4 * powSum 31 e5 < 2 * (3 ^ 8 * 7 * 17 ^ 2 * 19 ^ e4 * 31 ^ e5))
    (hdef6 : 2456 * powSum 3 8 * powSum 19 e4 * powSum 31 e5 * powSum p6 e6 < 2 * (3 ^ 8 * 7 * 17 ^ 2 * 19 ^ e4 * 31 ^ e5 * p6 ^ e6))
    (hdef7 : 2456 * powSum 3 8 * powSum 19 e4 * powSum 31 e5 * powSum p6 e6 * powSum p7 e7 < 2 * (3 ^ 8 * 7 * 17 ^ 2 * 19 ^ e4 * 31 ^ e5 * p6 ^ e6 * p7 ^ e7))
    (hab_raw : 2 * (3 ^ 8 * 7 * 17 ^ 2 * 19 ^ e4 * 31 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 2456 * powSum 3 8 * powSum 19 e4 * powSum 31 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot9_s7 : ¬ 9 ∣ 2456 * powSum 3 8 * powSum 19 e4 * powSum 31 e5 * powSum p6 e6 * powSum p7 e7) :
    checkW7 (Nat.beq ((2456 * powSum 3 8 * powSum 19 e4 * powSum 31 e5 * powSum p6 e6 * powSum p7 e7) % 3) 0) p7
      (3 ^ 8 * 7 * 17 ^ 2 * 19 ^ e4 * 31 ^ e5 * p6 ^ e6 * p7 ^ e7)
      (2456 * powSum 3 8 * powSum 19 e4 * powSum 31 e5 * powSum p6 e6 * powSum p7 e7) = true := by
  rcases he4_or with rfl | rfl | rfl | rfl | rfl | rfl
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 ^ 8 * 7 * 17 ^ 2 * 19 ^ 1 * 31 ^ 1 = 7817739867 := by norm_num
      have hs : 2456 * powSum 3 8 * powSum 19 1 * powSum 31 1 = 15468477440 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := false) (w5 := 7817739867) (s5 := 15468477440) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t8_1_1_p6 hp6 hp6_lo hp6_cap)
    · have hw : 3 ^ 8 * 7 * 17 ^ 2 * 19 ^ 1 * 31 ^ 2 = 242349935877 := by norm_num
      have hs : 2456 * powSum 3 8 * powSum 19 1 * powSum 31 2 = 480006190560 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := true) (w5 := 242349935877) (s5 := 480006190560) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t8_1_2_p6 hp6 hp6_lo hp6_cap)
    · have hw : 3 ^ 8 * 7 * 17 ^ 2 * 19 ^ 1 * 31 ^ 3 = 7512848012187 := by norm_num
      have hs : 2456 * powSum 3 8 * powSum 19 1 * powSum 31 3 = 14880675297280 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := false) (w5 := 7512848012187) (s5 := 14880675297280) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t8_1_3_p6 hp6 hp6_lo hp6_cap)
    · have hw : 3 ^ 8 * 7 * 17 ^ 2 * 19 ^ 1 * 31 ^ 4 = 232898288377797 := by norm_num
      have hs : 2456 * powSum 3 8 * powSum 19 1 * powSum 31 4 = 461301417605600 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := false) (w5 := 232898288377797) (s5 := 461301417605600) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t8_1_4_p6 hp6 hp6_lo hp6_cap)
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 223815255131062917 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 8 * 7 * 17 ^ 2 * 19 ^ 1 * 31 ^ 6 = 223815255131062917 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 ^ 8 * 7 * 17 ^ 2 * 19 ^ 2 * 31 ^ 1 = 148537057473 := by norm_num
      have hs : 2456 * powSum 3 8 * powSum 19 2 * powSum 31 1 = 294674495232 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := true) (w5 := 148537057473) (s5 := 294674495232) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t8_2_1_p6 hp6 hp6_lo hp6_cap)
    · exfalso; have h9 : 9 ∣ 2456 * powSum 3 8 * powSum 19 2 * powSum 31 2 := ⟨1016013103352, by simp only [powSum]⟩
      exact hnot9_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h9 _) _)
    · have hw : 3 ^ 8 * 7 * 17 ^ 2 * 19 ^ 2 * 31 ^ 3 = 142744112231553 := by norm_num
      have hs : 2456 * powSum 3 8 * powSum 19 2 * powSum 31 3 = 283476864413184 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := true) (w5 := 142744112231553) (s5 := 283476864413184) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t8_2_3_p6 hp6 hp6_lo hp6_cap)
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 4425067479178143 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 8 * 7 * 17 ^ 2 * 19 ^ 2 * 31 ^ 4 = 4425067479178143 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 4252489847490195423 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 8 * 7 * 17 ^ 2 * 19 ^ 2 * 31 ^ 6 = 4252489847490195423 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 ^ 8 * 7 * 17 ^ 2 * 19 ^ 3 * 31 ^ 1 = 2822204091987 := by norm_num
      have hs : 2456 * powSum 3 8 * powSum 19 3 * powSum 31 1 = 5599588833280 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := false) (w5 := 2822204091987) (s5 := 5599588833280) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t8_3_1_p6 hp6 hp6_lo hp6_cap)
    · have hw : 3 ^ 8 * 7 * 17 ^ 2 * 19 ^ 3 * 31 ^ 2 = 87488326851597 := by norm_num
      have hs : 2456 * powSum 3 8 * powSum 19 3 * powSum 31 2 = 173762240982720 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := true) (w5 := 87488326851597) (s5 := 173762240982720) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t8_3_2_p6 hp6 hp6_lo hp6_cap)
    · have hw : 3 ^ 8 * 7 * 17 ^ 2 * 19 ^ 3 * 31 ^ 3 = 2712138132399507 := by norm_num
      have hs : 2456 * powSum 3 8 * powSum 19 3 * powSum 31 3 = 5386804457615360 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := false) (w5 := 2712138132399507) (s5 := 5386804457615360) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t8_3_3_p6 hp6 hp6_lo hp6_cap)
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 84076282104384717 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 8 * 7 * 17 ^ 2 * 19 ^ 3 * 31 ^ 4 = 84076282104384717 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 80797307102313713037 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 8 * 7 * 17 ^ 2 * 19 ^ 3 * 31 ^ 6 = 80797307102313713037 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 ^ 8 * 7 * 17 ^ 2 * 19 ^ 4 * 31 ^ 1 = 53621877747753 := by norm_num
      have hs : 2456 * powSum 3 8 * powSum 19 4 * powSum 31 1 = 106392961256192 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := false) (w5 := 53621877747753) (s5 := 106392961256192) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t8_4_1_p6 hp6 hp6_lo hp6_cap)
    · have hw : 3 ^ 8 * 7 * 17 ^ 2 * 19 ^ 4 * 31 ^ 2 = 1662278210180343 := by norm_num
      have hs : 2456 * powSum 3 8 * powSum 19 4 * powSum 31 2 = 3301506578981208 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := true) (w5 := 1662278210180343) (s5 := 3301506578981208) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t8_4_2_p6 hp6 hp6_lo hp6_cap)
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 51530624515590633 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 8 * 7 * 17 ^ 2 * 19 ^ 4 * 31 ^ 3 = 51530624515590633 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 1597449359983309623 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 8 * 7 * 17 ^ 2 * 19 ^ 4 * 31 ^ 4 = 1597449359983309623 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 1535148834943960547703 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 8 * 7 * 17 ^ 2 * 19 ^ 4 * 31 ^ 6 = 1535148834943960547703 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 ^ 8 * 7 * 17 ^ 2 * 19 ^ 5 * 31 ^ 1 = 1018815677207307 := by norm_num
      have hs : 2456 * powSum 3 8 * powSum 19 5 * powSum 31 1 = 2021467037291520 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := true) (w5 := 1018815677207307) (s5 := 2021467037291520) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t8_5_1_p6 hp6 hp6_lo hp6_cap)
    · exfalso; have h9 : 9 ∣ 2456 * powSum 3 8 * powSum 19 5 * powSum 31 2 := ⟨6969849888994720, by simp only [powSum]⟩
      exact hnot9_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h9 _) _)
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 979081865796222027 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 8 * 7 * 17 ^ 2 * 19 ^ 5 * 31 ^ 3 = 979081865796222027 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 30351537839682882837 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 8 * 7 * 17 ^ 2 * 19 ^ 5 * 31 ^ 4 = 30351537839682882837 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 29167827863935250406357 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 8 * 7 * 17 ^ 2 * 19 ^ 5 * 31 ^ 6 = 29167827863935250406357 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he5_ge : 1 ≤ e5 := by rcases he5_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h5 : 31 ^ 1 ≤ 31 ^ e5 := Nat.pow_le_pow_right (by decide : 0 < 31) he5_ge
    have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 19357497866938833 * 61 * 63 * 65 ≤ n := by
      rw [hn_eq]
      have hm : 19357497866938833 ≤ 3 ^ 8 * 7 * 17 ^ 2 * 19 ^ 6 * 31 ^ e5 := by
        rw [show 19357497866938833 = 3 ^ 8 * 7 * 17 ^ 2 * 19 ^ 6 * 31 ^ 1 by norm_num]
        exact Nat.mul_le_mul_left _ h5
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])

lemma check_e3_9 {n e4 e5 p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 61 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (hp6_cap : p6 ≤ 128)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (he4_or : e4 = 1 ∨ e4 = 2 ∨ e4 = 3 ∨ e4 = 4 ∨ e4 = 5 ∨ e4 = 6) (he5_or : e5 = 1 ∨ e5 = 2 ∨ e5 = 3 ∨ e5 = 4 ∨ e5 = 6)
    (hn_eq : n = 3 ^ 9 * 7 * 17 ^ 2 * 19 ^ e4 * 31 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (hdef5 : 2456 * powSum 3 9 * powSum 19 e4 * powSum 31 e5 < 2 * (3 ^ 9 * 7 * 17 ^ 2 * 19 ^ e4 * 31 ^ e5))
    (hdef6 : 2456 * powSum 3 9 * powSum 19 e4 * powSum 31 e5 * powSum p6 e6 < 2 * (3 ^ 9 * 7 * 17 ^ 2 * 19 ^ e4 * 31 ^ e5 * p6 ^ e6))
    (hdef7 : 2456 * powSum 3 9 * powSum 19 e4 * powSum 31 e5 * powSum p6 e6 * powSum p7 e7 < 2 * (3 ^ 9 * 7 * 17 ^ 2 * 19 ^ e4 * 31 ^ e5 * p6 ^ e6 * p7 ^ e7))
    (hab_raw : 2 * (3 ^ 9 * 7 * 17 ^ 2 * 19 ^ e4 * 31 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 2456 * powSum 3 9 * powSum 19 e4 * powSum 31 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot9_s7 : ¬ 9 ∣ 2456 * powSum 3 9 * powSum 19 e4 * powSum 31 e5 * powSum p6 e6 * powSum p7 e7) :
    checkW7 (Nat.beq ((2456 * powSum 3 9 * powSum 19 e4 * powSum 31 e5 * powSum p6 e6 * powSum p7 e7) % 3) 0) p7
      (3 ^ 9 * 7 * 17 ^ 2 * 19 ^ e4 * 31 ^ e5 * p6 ^ e6 * p7 ^ e7)
      (2456 * powSum 3 9 * powSum 19 e4 * powSum 31 e5 * powSum p6 e6 * powSum p7 e7) = true := by
  rcases he4_or with rfl | rfl | rfl | rfl | rfl | rfl
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 ^ 9 * 7 * 17 ^ 2 * 19 ^ 1 * 31 ^ 1 = 23453219601 := by norm_num
      have hs : 2456 * powSum 3 9 * powSum 19 1 * powSum 31 1 = 46407004160 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := false) (w5 := 23453219601) (s5 := 46407004160) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t9_1_1_p6 hp6 hp6_lo hp6_cap)
    · have hw : 3 ^ 9 * 7 * 17 ^ 2 * 19 ^ 1 * 31 ^ 2 = 727049807631 := by norm_num
      have hs : 2456 * powSum 3 9 * powSum 19 1 * powSum 31 2 = 1440067347840 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := true) (w5 := 727049807631) (s5 := 1440067347840) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t9_1_2_p6 hp6 hp6_lo hp6_cap)
    · have hw : 3 ^ 9 * 7 * 17 ^ 2 * 19 ^ 1 * 31 ^ 3 = 22538544036561 := by norm_num
      have hs : 2456 * powSum 3 9 * powSum 19 1 * powSum 31 3 = 44643538001920 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := false) (w5 := 22538544036561) (s5 := 44643538001920) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t9_1_3_p6 hp6 hp6_lo hp6_cap)
    · have hw : 3 ^ 9 * 7 * 17 ^ 2 * 19 ^ 1 * 31 ^ 4 = 698694865133391 := by norm_num
      have hs : 2456 * powSum 3 9 * powSum 19 1 * powSum 31 4 = 1383951128278400 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := false) (w5 := 698694865133391) (s5 := 1383951128278400) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t9_1_4_p6 hp6 hp6_lo hp6_cap)
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 671445765393188751 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 9 * 7 * 17 ^ 2 * 19 ^ 1 * 31 ^ 6 = 671445765393188751 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 ^ 9 * 7 * 17 ^ 2 * 19 ^ 2 * 31 ^ 1 = 445611172419 := by norm_num
      have hs : 2456 * powSum 3 9 * powSum 19 2 * powSum 31 1 = 884053429248 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := true) (w5 := 445611172419) (s5 := 884053429248) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t9_2_1_p6 hp6 hp6_lo hp6_cap)
    · exfalso; have h9 : 9 ∣ 2456 * powSum 3 9 * powSum 19 2 * powSum 31 2 := ⟨3048142552928, by simp only [powSum]⟩
      exact hnot9_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h9 _) _)
    · have hw : 3 ^ 9 * 7 * 17 ^ 2 * 19 ^ 2 * 31 ^ 3 = 428232336694659 := by norm_num
      have hs : 2456 * powSum 3 9 * powSum 19 2 * powSum 31 3 = 850459398936576 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := true) (w5 := 428232336694659) (s5 := 850459398936576) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t9_2_3_p6 hp6 hp6_lo hp6_cap)
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 13275202437534429 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 9 * 7 * 17 ^ 2 * 19 ^ 2 * 31 ^ 4 = 13275202437534429 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 12757469542470586269 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 9 * 7 * 17 ^ 2 * 19 ^ 2 * 31 ^ 6 = 12757469542470586269 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 ^ 9 * 7 * 17 ^ 2 * 19 ^ 3 * 31 ^ 1 = 8466612275961 := by norm_num
      have hs : 2456 * powSum 3 9 * powSum 19 3 * powSum 31 1 = 16799335505920 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := false) (w5 := 8466612275961) (s5 := 16799335505920) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t9_3_1_p6 hp6 hp6_lo hp6_cap)
    · have hw : 3 ^ 9 * 7 * 17 ^ 2 * 19 ^ 3 * 31 ^ 2 = 262464980554791 := by norm_num
      have hs : 2456 * powSum 3 9 * powSum 19 3 * powSum 31 2 = 521304379918080 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := true) (w5 := 262464980554791) (s5 := 521304379918080) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t9_3_2_p6 hp6 hp6_lo hp6_cap)
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 8136414397198521 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 9 * 7 * 17 ^ 2 * 19 ^ 3 * 31 ^ 3 = 8136414397198521 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 252228846313154151 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 9 * 7 * 17 ^ 2 * 19 ^ 3 * 31 ^ 4 = 252228846313154151 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 242391921306941139111 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 9 * 7 * 17 ^ 2 * 19 ^ 3 * 31 ^ 6 = 242391921306941139111 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 ^ 9 * 7 * 17 ^ 2 * 19 ^ 4 * 31 ^ 1 = 160865633243259 := by norm_num
      have hs : 2456 * powSum 3 9 * powSum 19 4 * powSum 31 1 = 319189694962688 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := false) (w5 := 160865633243259) (s5 := 319189694962688) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t9_4_1_p6 hp6 hp6_lo hp6_cap)
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 4986834630541029 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 9 * 7 * 17 ^ 2 * 19 ^ 4 * 31 ^ 2 = 4986834630541029 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 154591873546771899 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 9 * 7 * 17 ^ 2 * 19 ^ 4 * 31 ^ 3 = 154591873546771899 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 4792348079949928869 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 9 * 7 * 17 ^ 2 * 19 ^ 4 * 31 ^ 4 = 4792348079949928869 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 4605446504831881643109 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 9 * 7 * 17 ^ 2 * 19 ^ 4 * 31 ^ 6 = 4605446504831881643109 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 ^ 9 * 7 * 17 ^ 2 * 19 ^ 5 * 31 ^ 1 = 3056447031621921 := by norm_num
      have hs : 2456 * powSum 3 9 * powSum 19 5 * powSum 31 1 = 6064606524641280 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := true) (w5 := 3056447031621921) (s5 := 6064606524641280) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t9_5_1_p6 hp6 hp6_lo hp6_cap)
    · exfalso; have h9 : 9 ∣ 2456 * powSum 3 9 * powSum 19 5 * powSum 31 2 := ⟨20910257913086080, by simp only [powSum]⟩
      exact hnot9_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h9 _) _)
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 2937245597388666081 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 9 * 7 * 17 ^ 2 * 19 ^ 5 * 31 ^ 3 = 2937245597388666081 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 91054613519048648511 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 9 * 7 * 17 ^ 2 * 19 ^ 5 * 31 ^ 4 = 91054613519048648511 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 87503483591805751219071 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 9 * 7 * 17 ^ 2 * 19 ^ 5 * 31 ^ 6 = 87503483591805751219071 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he5_ge : 1 ≤ e5 := by rcases he5_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h5 : 31 ^ 1 ≤ 31 ^ e5 := Nat.pow_le_pow_right (by decide : 0 < 31) he5_ge
    have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 58072493600816499 * 61 * 63 * 65 ≤ n := by
      rw [hn_eq]
      have hm : 58072493600816499 ≤ 3 ^ 9 * 7 * 17 ^ 2 * 19 ^ 6 * 31 ^ e5 := by
        rw [show 58072493600816499 = 3 ^ 9 * 7 * 17 ^ 2 * 19 ^ 6 * 31 ^ 1 by norm_num]
        exact Nat.mul_le_mul_left _ h5
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])

lemma check_e3_10 {n e4 e5 p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 61 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (hp6_cap : p6 ≤ 128)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (he4_or : e4 = 1 ∨ e4 = 2 ∨ e4 = 3 ∨ e4 = 4 ∨ e4 = 5 ∨ e4 = 6) (he5_or : e5 = 1 ∨ e5 = 2 ∨ e5 = 3 ∨ e5 = 4 ∨ e5 = 6)
    (hn_eq : n = 3 ^ 10 * 7 * 17 ^ 2 * 19 ^ e4 * 31 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (hdef5 : 2456 * powSum 3 10 * powSum 19 e4 * powSum 31 e5 < 2 * (3 ^ 10 * 7 * 17 ^ 2 * 19 ^ e4 * 31 ^ e5))
    (hdef6 : 2456 * powSum 3 10 * powSum 19 e4 * powSum 31 e5 * powSum p6 e6 < 2 * (3 ^ 10 * 7 * 17 ^ 2 * 19 ^ e4 * 31 ^ e5 * p6 ^ e6))
    (hdef7 : 2456 * powSum 3 10 * powSum 19 e4 * powSum 31 e5 * powSum p6 e6 * powSum p7 e7 < 2 * (3 ^ 10 * 7 * 17 ^ 2 * 19 ^ e4 * 31 ^ e5 * p6 ^ e6 * p7 ^ e7))
    (hab_raw : 2 * (3 ^ 10 * 7 * 17 ^ 2 * 19 ^ e4 * 31 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 2456 * powSum 3 10 * powSum 19 e4 * powSum 31 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot9_s7 : ¬ 9 ∣ 2456 * powSum 3 10 * powSum 19 e4 * powSum 31 e5 * powSum p6 e6 * powSum p7 e7) :
    checkW7 (Nat.beq ((2456 * powSum 3 10 * powSum 19 e4 * powSum 31 e5 * powSum p6 e6 * powSum p7 e7) % 3) 0) p7
      (3 ^ 10 * 7 * 17 ^ 2 * 19 ^ e4 * 31 ^ e5 * p6 ^ e6 * p7 ^ e7)
      (2456 * powSum 3 10 * powSum 19 e4 * powSum 31 e5 * powSum p6 e6 * powSum p7 e7) = true := by
  rcases he4_or with rfl | rfl | rfl | rfl | rfl | rfl
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 ^ 10 * 7 * 17 ^ 2 * 19 ^ 1 * 31 ^ 1 = 70359658803 := by norm_num
      have hs : 2456 * powSum 3 10 * powSum 19 1 * powSum 31 1 = 139222584320 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := false) (w5 := 70359658803) (s5 := 139222584320) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t10_1_1_p6 hp6 hp6_lo hp6_cap)
    · have hw : 3 ^ 10 * 7 * 17 ^ 2 * 19 ^ 1 * 31 ^ 2 = 2181149422893 := by norm_num
      have hs : 2456 * powSum 3 10 * powSum 19 1 * powSum 31 2 = 4320250819680 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := true) (w5 := 2181149422893) (s5 := 4320250819680) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t10_1_2_p6 hp6 hp6_lo hp6_cap)
    · have hw : 3 ^ 10 * 7 * 17 ^ 2 * 19 ^ 1 * 31 ^ 3 = 67615632109683 := by norm_num
      have hs : 2456 * powSum 3 10 * powSum 19 1 * powSum 31 3 = 133932126115840 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := false) (w5 := 67615632109683) (s5 := 133932126115840) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t10_1_3_p6 hp6 hp6_lo hp6_cap)
    · have hw : 3 ^ 10 * 7 * 17 ^ 2 * 19 ^ 1 * 31 ^ 4 = 2096084595400173 := by norm_num
      have hs : 2456 * powSum 3 10 * powSum 19 1 * powSum 31 4 = 4151900260296800 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := false) (w5 := 2096084595400173) (s5 := 4151900260296800) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t10_1_4_p6 hp6 hp6_lo hp6_cap)
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 2014337296179566253 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 10 * 7 * 17 ^ 2 * 19 ^ 1 * 31 ^ 6 = 2014337296179566253 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 ^ 10 * 7 * 17 ^ 2 * 19 ^ 2 * 31 ^ 1 = 1336833517257 := by norm_num
      have hs : 2456 * powSum 3 10 * powSum 19 2 * powSum 31 1 = 2652190231296 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := true) (w5 := 1336833517257) (s5 := 2652190231296) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t10_2_1_p6 hp6 hp6_lo hp6_cap)
    · exfalso; have h9 : 9 ∣ 2456 * powSum 3 10 * powSum 19 2 * powSum 31 2 := ⟨9144530901656, by simp only [powSum]⟩
      exact hnot9_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h9 _) _)
    · have hw : 3 ^ 10 * 7 * 17 ^ 2 * 19 ^ 2 * 31 ^ 3 = 1284697010083977 := by norm_num
      have hs : 2456 * powSum 3 10 * powSum 19 2 * powSum 31 3 = 2551407002506752 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := true) (w5 := 1284697010083977) (s5 := 2551407002506752) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t10_2_3_p6 hp6 hp6_lo hp6_cap)
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 39825607312603287 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 10 * 7 * 17 ^ 2 * 19 ^ 2 * 31 ^ 4 = 39825607312603287 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 38272408627411758807 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 10 * 7 * 17 ^ 2 * 19 ^ 2 * 31 ^ 6 = 38272408627411758807 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 ^ 10 * 7 * 17 ^ 2 * 19 ^ 3 * 31 ^ 1 = 25399836827883 := by norm_num
      have hs : 2456 * powSum 3 10 * powSum 19 3 * powSum 31 1 = 50398575523840 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := false) (w5 := 25399836827883) (s5 := 50398575523840) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t10_3_1_p6 hp6 hp6_lo hp6_cap)
    · have hw : 3 ^ 10 * 7 * 17 ^ 2 * 19 ^ 3 * 31 ^ 2 = 787394941664373 := by norm_num
      have hs : 2456 * powSum 3 10 * powSum 19 3 * powSum 31 2 = 1563930796724160 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := true) (w5 := 787394941664373) (s5 := 1563930796724160) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t10_3_2_p6 hp6 hp6_lo hp6_cap)
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 24409243191595563 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 10 * 7 * 17 ^ 2 * 19 ^ 3 * 31 ^ 3 = 24409243191595563 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 756686538939462453 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 10 * 7 * 17 ^ 2 * 19 ^ 3 * 31 ^ 4 = 756686538939462453 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 727175763920823417333 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 10 * 7 * 17 ^ 2 * 19 ^ 3 * 31 ^ 6 = 727175763920823417333 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 ^ 10 * 7 * 17 ^ 2 * 19 ^ 4 * 31 ^ 1 = 482596899729777 := by norm_num
      have hs : 2456 * powSum 3 10 * powSum 19 4 * powSum 31 1 = 957579896082176 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := false) (w5 := 482596899729777) (s5 := 957579896082176) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t10_4_1_p6 hp6 hp6_lo hp6_cap)
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 14960503891623087 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 10 * 7 * 17 ^ 2 * 19 ^ 4 * 31 ^ 2 = 14960503891623087 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 463775620640315697 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 10 * 7 * 17 ^ 2 * 19 ^ 4 * 31 ^ 3 = 463775620640315697 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 14377044239849786607 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 10 * 7 * 17 ^ 2 * 19 ^ 4 * 31 ^ 4 = 14377044239849786607 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 13816339514495644929327 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 10 * 7 * 17 ^ 2 * 19 ^ 4 * 31 ^ 6 = 13816339514495644929327 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he5_ge : 1 ≤ e5 := by rcases he5_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h5 : 31 ^ 1 ≤ 31 ^ e5 := Nat.pow_le_pow_right (by decide : 0 < 31) he5_ge
    have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 9169341094865763 * 61 * 63 * 65 ≤ n := by
      rw [hn_eq]
      have hm : 9169341094865763 ≤ 3 ^ 10 * 7 * 17 ^ 2 * 19 ^ 5 * 31 ^ e5 := by
        rw [show 9169341094865763 = 3 ^ 10 * 7 * 17 ^ 2 * 19 ^ 5 * 31 ^ 1 by norm_num]
        exact Nat.mul_le_mul_left _ h5
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he5_ge : 1 ≤ e5 := by rcases he5_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h5 : 31 ^ 1 ≤ 31 ^ e5 := Nat.pow_le_pow_right (by decide : 0 < 31) he5_ge
    have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 174217480802449497 * 61 * 63 * 65 ≤ n := by
      rw [hn_eq]
      have hm : 174217480802449497 ≤ 3 ^ 10 * 7 * 17 ^ 2 * 19 ^ 6 * 31 ^ e5 := by
        rw [show 174217480802449497 = 3 ^ 10 * 7 * 17 ^ 2 * 19 ^ 6 * 31 ^ 1 by norm_num]
        exact Nat.mul_le_mul_left _ h5
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])

lemma check_e3_11 {n e4 e5 p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 61 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (hp6_cap : p6 ≤ 128)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (he4_or : e4 = 1 ∨ e4 = 2 ∨ e4 = 3 ∨ e4 = 4 ∨ e4 = 5 ∨ e4 = 6) (he5_or : e5 = 1 ∨ e5 = 2 ∨ e5 = 3 ∨ e5 = 4 ∨ e5 = 6)
    (hn_eq : n = 3 ^ 11 * 7 * 17 ^ 2 * 19 ^ e4 * 31 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (hdef5 : 2456 * powSum 3 11 * powSum 19 e4 * powSum 31 e5 < 2 * (3 ^ 11 * 7 * 17 ^ 2 * 19 ^ e4 * 31 ^ e5))
    (hdef6 : 2456 * powSum 3 11 * powSum 19 e4 * powSum 31 e5 * powSum p6 e6 < 2 * (3 ^ 11 * 7 * 17 ^ 2 * 19 ^ e4 * 31 ^ e5 * p6 ^ e6))
    (hdef7 : 2456 * powSum 3 11 * powSum 19 e4 * powSum 31 e5 * powSum p6 e6 * powSum p7 e7 < 2 * (3 ^ 11 * 7 * 17 ^ 2 * 19 ^ e4 * 31 ^ e5 * p6 ^ e6 * p7 ^ e7))
    (hab_raw : 2 * (3 ^ 11 * 7 * 17 ^ 2 * 19 ^ e4 * 31 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 2456 * powSum 3 11 * powSum 19 e4 * powSum 31 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot9_s7 : ¬ 9 ∣ 2456 * powSum 3 11 * powSum 19 e4 * powSum 31 e5 * powSum p6 e6 * powSum p7 e7) :
    checkW7 (Nat.beq ((2456 * powSum 3 11 * powSum 19 e4 * powSum 31 e5 * powSum p6 e6 * powSum p7 e7) % 3) 0) p7
      (3 ^ 11 * 7 * 17 ^ 2 * 19 ^ e4 * 31 ^ e5 * p6 ^ e6 * p7 ^ e7)
      (2456 * powSum 3 11 * powSum 19 e4 * powSum 31 e5 * powSum p6 e6 * powSum p7 e7) = true := by
  rcases he4_or with rfl | rfl | rfl | rfl | rfl | rfl
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 ^ 11 * 7 * 17 ^ 2 * 19 ^ 1 * 31 ^ 1 = 211078976409 := by norm_num
      have hs : 2456 * powSum 3 11 * powSum 19 1 * powSum 31 1 = 417669324800 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := false) (w5 := 211078976409) (s5 := 417669324800) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t11_1_1_p6 hp6 hp6_lo hp6_cap)
    · have hw : 3 ^ 11 * 7 * 17 ^ 2 * 19 ^ 1 * 31 ^ 2 = 6543448268679 := by norm_num
      have hs : 2456 * powSum 3 11 * powSum 19 1 * powSum 31 2 = 12960801235200 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := true) (w5 := 6543448268679) (s5 := 12960801235200) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t11_1_2_p6 hp6 hp6_lo hp6_cap)
    · have hw : 3 ^ 11 * 7 * 17 ^ 2 * 19 ^ 1 * 31 ^ 3 = 202846896329049 := by norm_num
      have hs : 2456 * powSum 3 11 * powSum 19 1 * powSum 31 3 = 401797890457600 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := false) (w5 := 202846896329049) (s5 := 401797890457600) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t11_1_3_p6 hp6 hp6_lo hp6_cap)
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 6288253786200519 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 11 * 7 * 17 ^ 2 * 19 ^ 1 * 31 ^ 4 = 6288253786200519 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 6043011888538698759 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 11 * 7 * 17 ^ 2 * 19 ^ 1 * 31 ^ 6 = 6043011888538698759 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 ^ 11 * 7 * 17 ^ 2 * 19 ^ 2 * 31 ^ 1 = 4010500551771 := by norm_num
      have hs : 2456 * powSum 3 11 * powSum 19 2 * powSum 31 1 = 7956600637440 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := true) (w5 := 4010500551771) (s5 := 7956600637440) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t11_2_1_p6 hp6 hp6_lo hp6_cap)
    · exfalso; have h9 : 9 ∣ 2456 * powSum 3 11 * powSum 19 2 * powSum 31 2 := ⟨27433695947840, by simp only [powSum]⟩
      exact hnot9_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h9 _) _)
    · have hw : 3 ^ 11 * 7 * 17 ^ 2 * 19 ^ 2 * 31 ^ 3 = 3854091030251931 := by norm_num
      have hs : 2456 * powSum 3 11 * powSum 19 2 * powSum 31 3 = 7654249813217280 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := true) (w5 := 3854091030251931) (s5 := 7654249813217280) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t11_2_3_p6 hp6 hp6_lo hp6_cap)
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 119476821937809861 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 11 * 7 * 17 ^ 2 * 19 ^ 2 * 31 ^ 4 = 119476821937809861 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 114817225882235276421 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 11 * 7 * 17 ^ 2 * 19 ^ 2 * 31 ^ 6 = 114817225882235276421 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 ^ 11 * 7 * 17 ^ 2 * 19 ^ 3 * 31 ^ 1 = 76199510483649 := by norm_num
      have hs : 2456 * powSum 3 11 * powSum 19 3 * powSum 31 1 = 151196295577600 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := false) (w5 := 76199510483649) (s5 := 151196295577600) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t11_3_1_p6 hp6 hp6_lo hp6_cap)
    · have hw : 3 ^ 11 * 7 * 17 ^ 2 * 19 ^ 3 * 31 ^ 2 = 2362184824993119 := by norm_num
      have hs : 2456 * powSum 3 11 * powSum 19 3 * powSum 31 2 = 4691810047142400 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := true) (w5 := 2362184824993119) (s5 := 4691810047142400) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t11_3_2_p6 hp6 hp6_lo hp6_cap)
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 73227729574786689 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 11 * 7 * 17 ^ 2 * 19 ^ 3 * 31 ^ 3 = 73227729574786689 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 2270059616818387359 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 11 * 7 * 17 ^ 2 * 19 ^ 3 * 31 ^ 4 = 2270059616818387359 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 2181527291762470251999 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 11 * 7 * 17 ^ 2 * 19 ^ 3 * 31 ^ 6 = 2181527291762470251999 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 ^ 11 * 7 * 17 ^ 2 * 19 ^ 4 * 31 ^ 1 = 1447790699189331 := by norm_num
      have hs : 2456 * powSum 3 11 * powSum 19 4 * powSum 31 1 = 2872750499440640 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := false) (w5 := 1447790699189331) (s5 := 2872750499440640) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t11_4_1_p6 hp6 hp6_lo hp6_cap)
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 44881511674869261 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 11 * 7 * 17 ^ 2 * 19 ^ 4 * 31 ^ 2 = 44881511674869261 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 1391326861920947091 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 11 * 7 * 17 ^ 2 * 19 ^ 4 * 31 ^ 3 = 1391326861920947091 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 43131132719549359821 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 11 * 7 * 17 ^ 2 * 19 ^ 4 * 31 ^ 4 = 43131132719549359821 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 41449018543486934787981 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 11 * 7 * 17 ^ 2 * 19 ^ 4 * 31 ^ 6 = 41449018543486934787981 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he5_ge : 1 ≤ e5 := by rcases he5_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h5 : 31 ^ 1 ≤ 31 ^ e5 := Nat.pow_le_pow_right (by decide : 0 < 31) he5_ge
    have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 27508023284597289 * 61 * 63 * 65 ≤ n := by
      rw [hn_eq]
      have hm : 27508023284597289 ≤ 3 ^ 11 * 7 * 17 ^ 2 * 19 ^ 5 * 31 ^ e5 := by
        rw [show 27508023284597289 = 3 ^ 11 * 7 * 17 ^ 2 * 19 ^ 5 * 31 ^ 1 by norm_num]
        exact Nat.mul_le_mul_left _ h5
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he5_ge : 1 ≤ e5 := by rcases he5_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h5 : 31 ^ 1 ≤ 31 ^ e5 := Nat.pow_le_pow_right (by decide : 0 < 31) he5_ge
    have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 522652442407348491 * 61 * 63 * 65 ≤ n := by
      rw [hn_eq]
      have hm : 522652442407348491 ≤ 3 ^ 11 * 7 * 17 ^ 2 * 19 ^ 6 * 31 ^ e5 := by
        rw [show 522652442407348491 = 3 ^ 11 * 7 * 17 ^ 2 * 19 ^ 6 * 31 ^ 1 by norm_num]
        exact Nat.mul_le_mul_left _ h5
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])

lemma check_e3_12 {n e4 e5 p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 61 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (hp6_cap : p6 ≤ 128)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (he4_or : e4 = 1 ∨ e4 = 2 ∨ e4 = 3 ∨ e4 = 4 ∨ e4 = 5 ∨ e4 = 6) (he5_or : e5 = 1 ∨ e5 = 2 ∨ e5 = 3 ∨ e5 = 4 ∨ e5 = 6)
    (hn_eq : n = 3 ^ 12 * 7 * 17 ^ 2 * 19 ^ e4 * 31 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (hdef5 : 2456 * powSum 3 12 * powSum 19 e4 * powSum 31 e5 < 2 * (3 ^ 12 * 7 * 17 ^ 2 * 19 ^ e4 * 31 ^ e5))
    (hdef6 : 2456 * powSum 3 12 * powSum 19 e4 * powSum 31 e5 * powSum p6 e6 < 2 * (3 ^ 12 * 7 * 17 ^ 2 * 19 ^ e4 * 31 ^ e5 * p6 ^ e6))
    (hdef7 : 2456 * powSum 3 12 * powSum 19 e4 * powSum 31 e5 * powSum p6 e6 * powSum p7 e7 < 2 * (3 ^ 12 * 7 * 17 ^ 2 * 19 ^ e4 * 31 ^ e5 * p6 ^ e6 * p7 ^ e7))
    (hab_raw : 2 * (3 ^ 12 * 7 * 17 ^ 2 * 19 ^ e4 * 31 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 2456 * powSum 3 12 * powSum 19 e4 * powSum 31 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot9_s7 : ¬ 9 ∣ 2456 * powSum 3 12 * powSum 19 e4 * powSum 31 e5 * powSum p6 e6 * powSum p7 e7) :
    checkW7 (Nat.beq ((2456 * powSum 3 12 * powSum 19 e4 * powSum 31 e5 * powSum p6 e6 * powSum p7 e7) % 3) 0) p7
      (3 ^ 12 * 7 * 17 ^ 2 * 19 ^ e4 * 31 ^ e5 * p6 ^ e6 * p7 ^ e7)
      (2456 * powSum 3 12 * powSum 19 e4 * powSum 31 e5 * powSum p6 e6 * powSum p7 e7) = true := by
  rcases he4_or with rfl | rfl | rfl | rfl | rfl | rfl
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 ^ 12 * 7 * 17 ^ 2 * 19 ^ 1 * 31 ^ 1 = 633236929227 := by norm_num
      have hs : 2456 * powSum 3 12 * powSum 19 1 * powSum 31 1 = 1253009546240 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := false) (w5 := 633236929227) (s5 := 1253009546240) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t12_1_1_p6 hp6 hp6_lo hp6_cap)
    · have hw : 3 ^ 12 * 7 * 17 ^ 2 * 19 ^ 1 * 31 ^ 2 = 19630344806037 := by norm_num
      have hs : 2456 * powSum 3 12 * powSum 19 1 * powSum 31 2 = 38882452481760 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := true) (w5 := 19630344806037) (s5 := 38882452481760) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t12_1_2_p6 hp6 hp6_lo hp6_cap)
    · have hw : 3 ^ 12 * 7 * 17 ^ 2 * 19 ^ 1 * 31 ^ 3 = 608540688987147 := by norm_num
      have hs : 2456 * powSum 3 12 * powSum 19 1 * powSum 31 3 = 1205395183482880 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := false) (w5 := 608540688987147) (s5 := 1205395183482880) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t12_1_3_p6 hp6 hp6_lo hp6_cap)
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 18864761358601557 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 12 * 7 * 17 ^ 2 * 19 ^ 1 * 31 ^ 4 = 18864761358601557 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 18129035665616096277 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 12 * 7 * 17 ^ 2 * 19 ^ 1 * 31 ^ 6 = 18129035665616096277 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 ^ 12 * 7 * 17 ^ 2 * 19 ^ 2 * 31 ^ 1 = 12031501655313 := by norm_num
      have hs : 2456 * powSum 3 12 * powSum 19 2 * powSum 31 1 = 23869831855872 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := true) (w5 := 12031501655313) (s5 := 23869831855872) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t12_2_1_p6 hp6 hp6_lo hp6_cap)
    · exfalso; have h9 : 9 ∣ 2456 * powSum 3 12 * powSum 19 2 * powSum 31 2 := ⟨82301191086392, by simp only [powSum]⟩
      exact hnot9_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h9 _) _)
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 11562273090755793 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 12 * 7 * 17 ^ 2 * 19 ^ 2 * 31 ^ 3 = 11562273090755793 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 358430465813429583 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 12 * 7 * 17 ^ 2 * 19 ^ 2 * 31 ^ 4 = 358430465813429583 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 344451677646705829263 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 12 * 7 * 17 ^ 2 * 19 ^ 2 * 31 ^ 6 = 344451677646705829263 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 ^ 12 * 7 * 17 ^ 2 * 19 ^ 3 * 31 ^ 1 = 228598531450947 := by norm_num
      have hs : 2456 * powSum 3 12 * powSum 19 3 * powSum 31 1 = 453589455738880 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := false) (w5 := 228598531450947) (s5 := 453589455738880) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t12_3_1_p6 hp6 hp6_lo hp6_cap)
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 7086554474979357 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 12 * 7 * 17 ^ 2 * 19 ^ 3 * 31 ^ 2 = 7086554474979357 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 219683188724360067 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 12 * 7 * 17 ^ 2 * 19 ^ 3 * 31 ^ 3 = 219683188724360067 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 6810178850455162077 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 12 * 7 * 17 ^ 2 * 19 ^ 3 * 31 ^ 4 = 6810178850455162077 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 6544581875287410755997 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 12 * 7 * 17 ^ 2 * 19 ^ 3 * 31 ^ 6 = 6544581875287410755997 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he5_ge : 1 ≤ e5 := by rcases he5_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h5 : 31 ^ 1 ≤ 31 ^ e5 := Nat.pow_le_pow_right (by decide : 0 < 31) he5_ge
    have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 4343372097567993 * 61 * 63 * 65 ≤ n := by
      rw [hn_eq]
      have hm : 4343372097567993 ≤ 3 ^ 12 * 7 * 17 ^ 2 * 19 ^ 4 * 31 ^ e5 := by
        rw [show 4343372097567993 = 3 ^ 12 * 7 * 17 ^ 2 * 19 ^ 4 * 31 ^ 1 by norm_num]
        exact Nat.mul_le_mul_left _ h5
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he5_ge : 1 ≤ e5 := by rcases he5_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h5 : 31 ^ 1 ≤ 31 ^ e5 := Nat.pow_le_pow_right (by decide : 0 < 31) he5_ge
    have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 82524069853791867 * 61 * 63 * 65 ≤ n := by
      rw [hn_eq]
      have hm : 82524069853791867 ≤ 3 ^ 12 * 7 * 17 ^ 2 * 19 ^ 5 * 31 ^ e5 := by
        rw [show 82524069853791867 = 3 ^ 12 * 7 * 17 ^ 2 * 19 ^ 5 * 31 ^ 1 by norm_num]
        exact Nat.mul_le_mul_left _ h5
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he5_ge : 1 ≤ e5 := by rcases he5_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h5 : 31 ^ 1 ≤ 31 ^ e5 := Nat.pow_le_pow_right (by decide : 0 < 31) he5_ge
    have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 1567957327222045473 * 61 * 63 * 65 ≤ n := by
      rw [hn_eq]
      have hm : 1567957327222045473 ≤ 3 ^ 12 * 7 * 17 ^ 2 * 19 ^ 6 * 31 ^ e5 := by
        rw [show 1567957327222045473 = 3 ^ 12 * 7 * 17 ^ 2 * 19 ^ 6 * 31 ^ 1 by norm_num]
        exact Nat.mul_le_mul_left _ h5
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])

lemma check_e3_13 {n e4 e5 p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 61 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (hp6_cap : p6 ≤ 128)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (he4_or : e4 = 1 ∨ e4 = 2 ∨ e4 = 3 ∨ e4 = 4 ∨ e4 = 5 ∨ e4 = 6) (he5_or : e5 = 1 ∨ e5 = 2 ∨ e5 = 3 ∨ e5 = 4 ∨ e5 = 6)
    (hn_eq : n = 3 ^ 13 * 7 * 17 ^ 2 * 19 ^ e4 * 31 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (hdef5 : 2456 * powSum 3 13 * powSum 19 e4 * powSum 31 e5 < 2 * (3 ^ 13 * 7 * 17 ^ 2 * 19 ^ e4 * 31 ^ e5))
    (hdef6 : 2456 * powSum 3 13 * powSum 19 e4 * powSum 31 e5 * powSum p6 e6 < 2 * (3 ^ 13 * 7 * 17 ^ 2 * 19 ^ e4 * 31 ^ e5 * p6 ^ e6))
    (hdef7 : 2456 * powSum 3 13 * powSum 19 e4 * powSum 31 e5 * powSum p6 e6 * powSum p7 e7 < 2 * (3 ^ 13 * 7 * 17 ^ 2 * 19 ^ e4 * 31 ^ e5 * p6 ^ e6 * p7 ^ e7))
    (hab_raw : 2 * (3 ^ 13 * 7 * 17 ^ 2 * 19 ^ e4 * 31 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 2456 * powSum 3 13 * powSum 19 e4 * powSum 31 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot9_s7 : ¬ 9 ∣ 2456 * powSum 3 13 * powSum 19 e4 * powSum 31 e5 * powSum p6 e6 * powSum p7 e7) :
    checkW7 (Nat.beq ((2456 * powSum 3 13 * powSum 19 e4 * powSum 31 e5 * powSum p6 e6 * powSum p7 e7) % 3) 0) p7
      (3 ^ 13 * 7 * 17 ^ 2 * 19 ^ e4 * 31 ^ e5 * p6 ^ e6 * p7 ^ e7)
      (2456 * powSum 3 13 * powSum 19 e4 * powSum 31 e5 * powSum p6 e6 * powSum p7 e7) = true := by
  rcases he4_or with rfl | rfl | rfl | rfl | rfl | rfl
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 ^ 13 * 7 * 17 ^ 2 * 19 ^ 1 * 31 ^ 1 = 1899710787681 := by norm_num
      have hs : 2456 * powSum 3 13 * powSum 19 1 * powSum 31 1 = 3759030210560 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := false) (w5 := 1899710787681) (s5 := 3759030210560) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t13_1_1_p6 hp6 hp6_lo hp6_cap)
    · have hw : 3 ^ 13 * 7 * 17 ^ 2 * 19 ^ 1 * 31 ^ 2 = 58891034418111 := by norm_num
      have hs : 2456 * powSum 3 13 * powSum 19 1 * powSum 31 2 = 116647406221440 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := true) (w5 := 58891034418111) (s5 := 116647406221440) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t13_1_2_p6 hp6 hp6_lo hp6_cap)
    · have hw : 3 ^ 13 * 7 * 17 ^ 2 * 19 ^ 1 * 31 ^ 3 = 1825622066961441 := by norm_num
      have hs : 2456 * powSum 3 13 * powSum 19 1 * powSum 31 3 = 3616187062558720 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := false) (w5 := 1825622066961441) (s5 := 3616187062558720) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t13_1_3_p6 hp6 hp6_lo hp6_cap)
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 56594284075804671 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 13 * 7 * 17 ^ 2 * 19 ^ 1 * 31 ^ 4 = 56594284075804671 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 54387106996848288831 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 13 * 7 * 17 ^ 2 * 19 ^ 1 * 31 ^ 6 = 54387106996848288831 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 ^ 13 * 7 * 17 ^ 2 * 19 ^ 2 * 31 ^ 1 = 36094504965939 := by norm_num
      have hs : 2456 * powSum 3 13 * powSum 19 2 * powSum 31 1 = 71609525511168 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := true) (w5 := 36094504965939) (s5 := 71609525511168) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t13_2_1_p6 hp6 hp6_lo hp6_cap)
    · exfalso; have h9 : 9 ∣ 2456 * powSum 3 13 * powSum 19 2 * powSum 31 2 := ⟨246903676502048, by simp only [powSum]⟩
      exact hnot9_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h9 _) _)
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 34686819272267379 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 13 * 7 * 17 ^ 2 * 19 ^ 2 * 31 ^ 3 = 34686819272267379 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 1075291397440288749 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 13 * 7 * 17 ^ 2 * 19 ^ 2 * 31 ^ 4 = 1075291397440288749 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 1033355032940117487789 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 13 * 7 * 17 ^ 2 * 19 ^ 2 * 31 ^ 6 = 1033355032940117487789 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 ^ 13 * 7 * 17 ^ 2 * 19 ^ 3 * 31 ^ 1 = 685795594352841 := by norm_num
      have hs : 2456 * powSum 3 13 * powSum 19 3 * powSum 31 1 = 1360768936222720 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := false) (w5 := 685795594352841) (s5 := 1360768936222720) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t13_3_1_p6 hp6 hp6_lo hp6_cap)
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 21259663424938071 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 13 * 7 * 17 ^ 2 * 19 ^ 3 * 31 ^ 2 = 21259663424938071 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 659049566173080201 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 13 * 7 * 17 ^ 2 * 19 ^ 3 * 31 ^ 3 = 659049566173080201 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 20430536551365486231 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 13 * 7 * 17 ^ 2 * 19 ^ 3 * 31 ^ 4 = 20430536551365486231 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 19633745625862232267991 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 13 * 7 * 17 ^ 2 * 19 ^ 3 * 31 ^ 6 = 19633745625862232267991 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he5_ge : 1 ≤ e5 := by rcases he5_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h5 : 31 ^ 1 ≤ 31 ^ e5 := Nat.pow_le_pow_right (by decide : 0 < 31) he5_ge
    have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 13030116292703979 * 61 * 63 * 65 ≤ n := by
      rw [hn_eq]
      have hm : 13030116292703979 ≤ 3 ^ 13 * 7 * 17 ^ 2 * 19 ^ 4 * 31 ^ e5 := by
        rw [show 13030116292703979 = 3 ^ 13 * 7 * 17 ^ 2 * 19 ^ 4 * 31 ^ 1 by norm_num]
        exact Nat.mul_le_mul_left _ h5
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he5_ge : 1 ≤ e5 := by rcases he5_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h5 : 31 ^ 1 ≤ 31 ^ e5 := Nat.pow_le_pow_right (by decide : 0 < 31) he5_ge
    have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 247572209561375601 * 61 * 63 * 65 ≤ n := by
      rw [hn_eq]
      have hm : 247572209561375601 ≤ 3 ^ 13 * 7 * 17 ^ 2 * 19 ^ 5 * 31 ^ e5 := by
        rw [show 247572209561375601 = 3 ^ 13 * 7 * 17 ^ 2 * 19 ^ 5 * 31 ^ 1 by norm_num]
        exact Nat.mul_le_mul_left _ h5
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he5_ge : 1 ≤ e5 := by rcases he5_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h5 : 31 ^ 1 ≤ 31 ^ e5 := Nat.pow_le_pow_right (by decide : 0 < 31) he5_ge
    have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 4703871981666136419 * 61 * 63 * 65 ≤ n := by
      rw [hn_eq]
      have hm : 4703871981666136419 ≤ 3 ^ 13 * 7 * 17 ^ 2 * 19 ^ 6 * 31 ^ e5 := by
        rw [show 4703871981666136419 = 3 ^ 13 * 7 * 17 ^ 2 * 19 ^ 6 * 31 ^ 1 by norm_num]
        exact Nat.mul_le_mul_left _ h5
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])

lemma check_e3_14 {n e4 e5 p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 61 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (hp6_cap : p6 ≤ 128)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (he4_or : e4 = 1 ∨ e4 = 2 ∨ e4 = 3 ∨ e4 = 4 ∨ e4 = 5 ∨ e4 = 6) (he5_or : e5 = 1 ∨ e5 = 2 ∨ e5 = 3 ∨ e5 = 4 ∨ e5 = 6)
    (hn_eq : n = 3 ^ 14 * 7 * 17 ^ 2 * 19 ^ e4 * 31 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (hdef5 : 2456 * powSum 3 14 * powSum 19 e4 * powSum 31 e5 < 2 * (3 ^ 14 * 7 * 17 ^ 2 * 19 ^ e4 * 31 ^ e5))
    (hdef6 : 2456 * powSum 3 14 * powSum 19 e4 * powSum 31 e5 * powSum p6 e6 < 2 * (3 ^ 14 * 7 * 17 ^ 2 * 19 ^ e4 * 31 ^ e5 * p6 ^ e6))
    (hdef7 : 2456 * powSum 3 14 * powSum 19 e4 * powSum 31 e5 * powSum p6 e6 * powSum p7 e7 < 2 * (3 ^ 14 * 7 * 17 ^ 2 * 19 ^ e4 * 31 ^ e5 * p6 ^ e6 * p7 ^ e7))
    (hab_raw : 2 * (3 ^ 14 * 7 * 17 ^ 2 * 19 ^ e4 * 31 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 2456 * powSum 3 14 * powSum 19 e4 * powSum 31 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot9_s7 : ¬ 9 ∣ 2456 * powSum 3 14 * powSum 19 e4 * powSum 31 e5 * powSum p6 e6 * powSum p7 e7) :
    checkW7 (Nat.beq ((2456 * powSum 3 14 * powSum 19 e4 * powSum 31 e5 * powSum p6 e6 * powSum p7 e7) % 3) 0) p7
      (3 ^ 14 * 7 * 17 ^ 2 * 19 ^ e4 * 31 ^ e5 * p6 ^ e6 * p7 ^ e7)
      (2456 * powSum 3 14 * powSum 19 e4 * powSum 31 e5 * powSum p6 e6 * powSum p7 e7) = true := by
  rcases he4_or with rfl | rfl | rfl | rfl | rfl | rfl
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 ^ 14 * 7 * 17 ^ 2 * 19 ^ 1 * 31 ^ 1 = 5699132363043 := by norm_num
      have hs : 2456 * powSum 3 14 * powSum 19 1 * powSum 31 1 = 11277092203520 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := false) (w5 := 5699132363043) (s5 := 11277092203520) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t14_1_1_p6 hp6 hp6_lo hp6_cap)
    · have hw : 3 ^ 14 * 7 * 17 ^ 2 * 19 ^ 1 * 31 ^ 2 = 176673103254333 := by norm_num
      have hs : 2456 * powSum 3 14 * powSum 19 1 * powSum 31 2 = 349942267440480 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := true) (w5 := 176673103254333) (s5 := 349942267440480) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t14_1_2_p6 hp6 hp6_lo hp6_cap)
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 5476866200884323 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 14 * 7 * 17 ^ 2 * 19 ^ 1 * 31 ^ 3 = 5476866200884323 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 169782852227414013 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 14 * 7 * 17 ^ 2 * 19 ^ 1 * 31 ^ 4 = 169782852227414013 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 163161320990544866493 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 14 * 7 * 17 ^ 2 * 19 ^ 1 * 31 ^ 6 = 163161320990544866493 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 ^ 14 * 7 * 17 ^ 2 * 19 ^ 2 * 31 ^ 1 = 108283514897817 := by norm_num
      have hs : 2456 * powSum 3 14 * powSum 19 2 * powSum 31 1 = 214828606477056 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := true) (w5 := 108283514897817) (s5 := 214828606477056) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t14_2_1_p6 hp6 hp6_lo hp6_cap)
    · exfalso; have h9 : 9 ∣ 2456 * powSum 3 14 * powSum 19 2 * powSum 31 2 := ⟨740711132749016, by simp only [powSum]⟩
      exact hnot9_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h9 _) _)
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 104060457816802137 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 14 * 7 * 17 ^ 2 * 19 ^ 2 * 31 ^ 3 = 104060457816802137 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 3225874192320866247 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 14 * 7 * 17 ^ 2 * 19 ^ 2 * 31 ^ 4 = 3225874192320866247 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 3100065098820352463367 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 14 * 7 * 17 ^ 2 * 19 ^ 2 * 31 ^ 6 = 3100065098820352463367 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 ^ 14 * 7 * 17 ^ 2 * 19 ^ 3 * 31 ^ 1 = 2057386783058523 := by norm_num
      have hs : 2456 * powSum 3 14 * powSum 19 3 * powSum 31 1 = 4082307377674240 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := false) (w5 := 2057386783058523) (s5 := 4082307377674240) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t14_3_1_p6 hp6 hp6_lo hp6_cap)
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 63778990274814213 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 14 * 7 * 17 ^ 2 * 19 ^ 3 * 31 ^ 2 = 63778990274814213 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 1977148698519240603 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 14 * 7 * 17 ^ 2 * 19 ^ 3 * 31 ^ 3 = 1977148698519240603 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 61291609654096458693 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 14 * 7 * 17 ^ 2 * 19 ^ 3 * 31 ^ 4 = 61291609654096458693 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 58901236877586696803973 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 14 * 7 * 17 ^ 2 * 19 ^ 3 * 31 ^ 6 = 58901236877586696803973 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he5_ge : 1 ≤ e5 := by rcases he5_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h5 : 31 ^ 1 ≤ 31 ^ e5 := Nat.pow_le_pow_right (by decide : 0 < 31) he5_ge
    have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 39090348878111937 * 61 * 63 * 65 ≤ n := by
      rw [hn_eq]
      have hm : 39090348878111937 ≤ 3 ^ 14 * 7 * 17 ^ 2 * 19 ^ 4 * 31 ^ e5 := by
        rw [show 39090348878111937 = 3 ^ 14 * 7 * 17 ^ 2 * 19 ^ 4 * 31 ^ 1 by norm_num]
        exact Nat.mul_le_mul_left _ h5
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he5_ge : 1 ≤ e5 := by rcases he5_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h5 : 31 ^ 1 ≤ 31 ^ e5 := Nat.pow_le_pow_right (by decide : 0 < 31) he5_ge
    have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 742716628684126803 * 61 * 63 * 65 ≤ n := by
      rw [hn_eq]
      have hm : 742716628684126803 ≤ 3 ^ 14 * 7 * 17 ^ 2 * 19 ^ 5 * 31 ^ e5 := by
        rw [show 742716628684126803 = 3 ^ 14 * 7 * 17 ^ 2 * 19 ^ 5 * 31 ^ 1 by norm_num]
        exact Nat.mul_le_mul_left _ h5
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he5_ge : 1 ≤ e5 := by rcases he5_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h5 : 31 ^ 1 ≤ 31 ^ e5 := Nat.pow_le_pow_right (by decide : 0 < 31) he5_ge
    have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 14111615944998409257 * 61 * 63 * 65 ≤ n := by
      rw [hn_eq]
      have hm : 14111615944998409257 ≤ 3 ^ 14 * 7 * 17 ^ 2 * 19 ^ 6 * 31 ^ e5 := by
        rw [show 14111615944998409257 = 3 ^ 14 * 7 * 17 ^ 2 * 19 ^ 6 * 31 ^ 1 by norm_num]
        exact Nat.mul_le_mul_left _ h5
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])

lemma check_e3_16 {n e4 e5 p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 61 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (hp6_cap : p6 ≤ 128)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (he4_or : e4 = 1 ∨ e4 = 2 ∨ e4 = 3 ∨ e4 = 4 ∨ e4 = 5 ∨ e4 = 6) (he5_or : e5 = 1 ∨ e5 = 2 ∨ e5 = 3 ∨ e5 = 4 ∨ e5 = 6)
    (hn_eq : n = 3 ^ 16 * 7 * 17 ^ 2 * 19 ^ e4 * 31 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (hdef5 : 2456 * powSum 3 16 * powSum 19 e4 * powSum 31 e5 < 2 * (3 ^ 16 * 7 * 17 ^ 2 * 19 ^ e4 * 31 ^ e5))
    (hdef6 : 2456 * powSum 3 16 * powSum 19 e4 * powSum 31 e5 * powSum p6 e6 < 2 * (3 ^ 16 * 7 * 17 ^ 2 * 19 ^ e4 * 31 ^ e5 * p6 ^ e6))
    (hdef7 : 2456 * powSum 3 16 * powSum 19 e4 * powSum 31 e5 * powSum p6 e6 * powSum p7 e7 < 2 * (3 ^ 16 * 7 * 17 ^ 2 * 19 ^ e4 * 31 ^ e5 * p6 ^ e6 * p7 ^ e7))
    (hab_raw : 2 * (3 ^ 16 * 7 * 17 ^ 2 * 19 ^ e4 * 31 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 2456 * powSum 3 16 * powSum 19 e4 * powSum 31 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot9_s7 : ¬ 9 ∣ 2456 * powSum 3 16 * powSum 19 e4 * powSum 31 e5 * powSum p6 e6 * powSum p7 e7) :
    checkW7 (Nat.beq ((2456 * powSum 3 16 * powSum 19 e4 * powSum 31 e5 * powSum p6 e6 * powSum p7 e7) % 3) 0) p7
      (3 ^ 16 * 7 * 17 ^ 2 * 19 ^ e4 * 31 ^ e5 * p6 ^ e6 * p7 ^ e7)
      (2456 * powSum 3 16 * powSum 19 e4 * powSum 31 e5 * powSum p6 e6 * powSum p7 e7) = true := by
  rcases he4_or with rfl | rfl | rfl | rfl | rfl | rfl
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 ^ 16 * 7 * 17 ^ 2 * 19 ^ 1 * 31 ^ 1 = 51292191267387 := by norm_num
      have hs : 2456 * powSum 3 16 * powSum 19 1 * powSum 31 1 = 101493836119040 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := false) (w5 := 51292191267387) (s5 := 101493836119040) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t16_1_1_p6 hp6 hp6_lo hp6_cap)
    · have hw : 3 ^ 16 * 7 * 17 ^ 2 * 19 ^ 1 * 31 ^ 2 = 1590057929288997 := by norm_num
      have hs : 2456 * powSum 3 16 * powSum 19 1 * powSum 31 2 = 3149480602068960 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := true) (w5 := 1590057929288997) (s5 := 3149480602068960) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t16_1_2_p6 hp6 hp6_lo hp6_cap)
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 49291795807958907 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 16 * 7 * 17 ^ 2 * 19 ^ 1 * 31 ^ 3 = 49291795807958907 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 1528045670046726117 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 16 * 7 * 17 ^ 2 * 19 ^ 1 * 31 ^ 4 = 1528045670046726117 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 1468451888914903798437 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 16 * 7 * 17 ^ 2 * 19 ^ 1 * 31 ^ 6 = 1468451888914903798437 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 ^ 16 * 7 * 17 ^ 2 * 19 ^ 2 * 31 ^ 1 = 974551634080353 := by norm_num
      have hs : 2456 * powSum 3 16 * powSum 19 2 * powSum 31 1 = 1933457578067712 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := true) (w5 := 974551634080353) (s5 := 1933457578067712) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t16_2_1_p6 hp6 hp6_lo hp6_cap)
    · exfalso; have h9 : 9 ∣ 2456 * powSum 3 16 * powSum 19 2 * powSum 31 2 := ⟨6666400607712632, by simp only [powSum]⟩
      exact hnot9_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h9 _) _)
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 936544120351219233 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 16 * 7 * 17 ^ 2 * 19 ^ 2 * 31 ^ 3 = 936544120351219233 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 29032867730887796223 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 16 * 7 * 17 ^ 2 * 19 ^ 2 * 31 ^ 4 = 29032867730887796223 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 27900585889383172170303 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 16 * 7 * 17 ^ 2 * 19 ^ 2 * 31 ^ 6 = 27900585889383172170303 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he5_ge : 1 ≤ e5 := by rcases he5_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h5 : 31 ^ 1 ≤ 31 ^ e5 := Nat.pow_le_pow_right (by decide : 0 < 31) he5_ge
    have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 18516481047526707 * 61 * 63 * 65 ≤ n := by
      rw [hn_eq]
      have hm : 18516481047526707 ≤ 3 ^ 16 * 7 * 17 ^ 2 * 19 ^ 3 * 31 ^ e5 := by
        rw [show 18516481047526707 = 3 ^ 16 * 7 * 17 ^ 2 * 19 ^ 3 * 31 ^ 1 by norm_num]
        exact Nat.mul_le_mul_left _ h5
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he5_ge : 1 ≤ e5 := by rcases he5_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h5 : 31 ^ 1 ≤ 31 ^ e5 := Nat.pow_le_pow_right (by decide : 0 < 31) he5_ge
    have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 351813139903007433 * 61 * 63 * 65 ≤ n := by
      rw [hn_eq]
      have hm : 351813139903007433 ≤ 3 ^ 16 * 7 * 17 ^ 2 * 19 ^ 4 * 31 ^ e5 := by
        rw [show 351813139903007433 = 3 ^ 16 * 7 * 17 ^ 2 * 19 ^ 4 * 31 ^ 1 by norm_num]
        exact Nat.mul_le_mul_left _ h5
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he5_ge : 1 ≤ e5 := by rcases he5_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h5 : 31 ^ 1 ≤ 31 ^ e5 := Nat.pow_le_pow_right (by decide : 0 < 31) he5_ge
    have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 6684449658157141227 * 61 * 63 * 65 ≤ n := by
      rw [hn_eq]
      have hm : 6684449658157141227 ≤ 3 ^ 16 * 7 * 17 ^ 2 * 19 ^ 5 * 31 ^ e5 := by
        rw [show 6684449658157141227 = 3 ^ 16 * 7 * 17 ^ 2 * 19 ^ 5 * 31 ^ 1 by norm_num]
        exact Nat.mul_le_mul_left _ h5
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he5_ge : 1 ≤ e5 := by rcases he5_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h5 : 31 ^ 1 ≤ 31 ^ e5 := Nat.pow_le_pow_right (by decide : 0 < 31) he5_ge
    have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 127004543504985683313 * 61 * 63 * 65 ≤ n := by
      rw [hn_eq]
      have hm : 127004543504985683313 ≤ 3 ^ 16 * 7 * 17 ^ 2 * 19 ^ 6 * 31 ^ e5 := by
        rw [show 127004543504985683313 = 3 ^ 16 * 7 * 17 ^ 2 * 19 ^ 6 * 31 ^ 1 by norm_num]
        exact Nat.mul_le_mul_left _ h5
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])

lemma check_e3_18 {n e4 e5 p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 61 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (hp6_cap : p6 ≤ 128)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (he4_or : e4 = 1 ∨ e4 = 2 ∨ e4 = 3 ∨ e4 = 4 ∨ e4 = 5 ∨ e4 = 6) (he5_or : e5 = 1 ∨ e5 = 2 ∨ e5 = 3 ∨ e5 = 4 ∨ e5 = 6)
    (hn_eq : n = 3 ^ 18 * 7 * 17 ^ 2 * 19 ^ e4 * 31 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (hdef5 : 2456 * powSum 3 18 * powSum 19 e4 * powSum 31 e5 < 2 * (3 ^ 18 * 7 * 17 ^ 2 * 19 ^ e4 * 31 ^ e5))
    (hdef6 : 2456 * powSum 3 18 * powSum 19 e4 * powSum 31 e5 * powSum p6 e6 < 2 * (3 ^ 18 * 7 * 17 ^ 2 * 19 ^ e4 * 31 ^ e5 * p6 ^ e6))
    (hdef7 : 2456 * powSum 3 18 * powSum 19 e4 * powSum 31 e5 * powSum p6 e6 * powSum p7 e7 < 2 * (3 ^ 18 * 7 * 17 ^ 2 * 19 ^ e4 * 31 ^ e5 * p6 ^ e6 * p7 ^ e7))
    (hab_raw : 2 * (3 ^ 18 * 7 * 17 ^ 2 * 19 ^ e4 * 31 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 2456 * powSum 3 18 * powSum 19 e4 * powSum 31 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot9_s7 : ¬ 9 ∣ 2456 * powSum 3 18 * powSum 19 e4 * powSum 31 e5 * powSum p6 e6 * powSum p7 e7) :
    checkW7 (Nat.beq ((2456 * powSum 3 18 * powSum 19 e4 * powSum 31 e5 * powSum p6 e6 * powSum p7 e7) % 3) 0) p7
      (3 ^ 18 * 7 * 17 ^ 2 * 19 ^ e4 * 31 ^ e5 * p6 ^ e6 * p7 ^ e7)
      (2456 * powSum 3 18 * powSum 19 e4 * powSum 31 e5 * powSum p6 e6 * powSum p7 e7) = true := by
  rcases he4_or with rfl | rfl | rfl | rfl | rfl | rfl
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 ^ 18 * 7 * 17 ^ 2 * 19 ^ 1 * 31 ^ 1 = 461629721406483 := by norm_num
      have hs : 2456 * powSum 3 18 * powSum 19 1 * powSum 31 1 = 913444531358720 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := false) (w5 := 461629721406483) (s5 := 913444531358720) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t18_1_1_p6 hp6 hp6_lo hp6_cap)
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 14310521363600973 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 18 * 7 * 17 ^ 2 * 19 ^ 1 * 31 ^ 2 = 14310521363600973 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 443626162271630163 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 18 * 7 * 17 ^ 2 * 19 ^ 1 * 31 ^ 3 = 443626162271630163 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 13752411030420535053 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 18 * 7 * 17 ^ 2 * 19 ^ 1 * 31 ^ 4 = 13752411030420535053 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 13216067000234134185933 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 18 * 7 * 17 ^ 2 * 19 ^ 1 * 31 ^ 6 = 13216067000234134185933 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he5_ge : 1 ≤ e5 := by rcases he5_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h5 : 31 ^ 1 ≤ 31 ^ e5 := Nat.pow_le_pow_right (by decide : 0 < 31) he5_ge
    have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 8770964706723177 * 61 * 63 * 65 ≤ n := by
      rw [hn_eq]
      have hm : 8770964706723177 ≤ 3 ^ 18 * 7 * 17 ^ 2 * 19 ^ 2 * 31 ^ e5 := by
        rw [show 8770964706723177 = 3 ^ 18 * 7 * 17 ^ 2 * 19 ^ 2 * 31 ^ 1 by norm_num]
        exact Nat.mul_le_mul_left _ h5
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he5_ge : 1 ≤ e5 := by rcases he5_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h5 : 31 ^ 1 ≤ 31 ^ e5 := Nat.pow_le_pow_right (by decide : 0 < 31) he5_ge
    have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 166648329427740363 * 61 * 63 * 65 ≤ n := by
      rw [hn_eq]
      have hm : 166648329427740363 ≤ 3 ^ 18 * 7 * 17 ^ 2 * 19 ^ 3 * 31 ^ e5 := by
        rw [show 166648329427740363 = 3 ^ 18 * 7 * 17 ^ 2 * 19 ^ 3 * 31 ^ 1 by norm_num]
        exact Nat.mul_le_mul_left _ h5
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he5_ge : 1 ≤ e5 := by rcases he5_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h5 : 31 ^ 1 ≤ 31 ^ e5 := Nat.pow_le_pow_right (by decide : 0 < 31) he5_ge
    have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 3166318259127066897 * 61 * 63 * 65 ≤ n := by
      rw [hn_eq]
      have hm : 3166318259127066897 ≤ 3 ^ 18 * 7 * 17 ^ 2 * 19 ^ 4 * 31 ^ e5 := by
        rw [show 3166318259127066897 = 3 ^ 18 * 7 * 17 ^ 2 * 19 ^ 4 * 31 ^ 1 by norm_num]
        exact Nat.mul_le_mul_left _ h5
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he5_ge : 1 ≤ e5 := by rcases he5_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h5 : 31 ^ 1 ≤ 31 ^ e5 := Nat.pow_le_pow_right (by decide : 0 < 31) he5_ge
    have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 60160046923414271043 * 61 * 63 * 65 ≤ n := by
      rw [hn_eq]
      have hm : 60160046923414271043 ≤ 3 ^ 18 * 7 * 17 ^ 2 * 19 ^ 5 * 31 ^ e5 := by
        rw [show 60160046923414271043 = 3 ^ 18 * 7 * 17 ^ 2 * 19 ^ 5 * 31 ^ 1 by norm_num]
        exact Nat.mul_le_mul_left _ h5
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he5_ge : 1 ≤ e5 := by rcases he5_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h5 : 31 ^ 1 ≤ 31 ^ e5 := Nat.pow_le_pow_right (by decide : 0 < 31) he5_ge
    have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 1143040891544871149817 * 61 * 63 * 65 ≤ n := by
      rw [hn_eq]
      have hm : 1143040891544871149817 ≤ 3 ^ 18 * 7 * 17 ^ 2 * 19 ^ 6 * 31 ^ e5 := by
        rw [show 1143040891544871149817 = 3 ^ 18 * 7 * 17 ^ 2 * 19 ^ 6 * 31 ^ 1 by norm_num]
        exact Nat.mul_le_mul_left _ h5
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])

lemma check_e3_19 {n e4 e5 p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 61 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (hp6_cap : p6 ≤ 128)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (he4_or : e4 = 1 ∨ e4 = 2 ∨ e4 = 3 ∨ e4 = 4 ∨ e4 = 5 ∨ e4 = 6) (he5_or : e5 = 1 ∨ e5 = 2 ∨ e5 = 3 ∨ e5 = 4 ∨ e5 = 6)
    (hn_eq : n = 3 ^ 19 * 7 * 17 ^ 2 * 19 ^ e4 * 31 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (hdef5 : 2456 * powSum 3 19 * powSum 19 e4 * powSum 31 e5 < 2 * (3 ^ 19 * 7 * 17 ^ 2 * 19 ^ e4 * 31 ^ e5))
    (hdef6 : 2456 * powSum 3 19 * powSum 19 e4 * powSum 31 e5 * powSum p6 e6 < 2 * (3 ^ 19 * 7 * 17 ^ 2 * 19 ^ e4 * 31 ^ e5 * p6 ^ e6))
    (hdef7 : 2456 * powSum 3 19 * powSum 19 e4 * powSum 31 e5 * powSum p6 e6 * powSum p7 e7 < 2 * (3 ^ 19 * 7 * 17 ^ 2 * 19 ^ e4 * 31 ^ e5 * p6 ^ e6 * p7 ^ e7))
    (hab_raw : 2 * (3 ^ 19 * 7 * 17 ^ 2 * 19 ^ e4 * 31 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 2456 * powSum 3 19 * powSum 19 e4 * powSum 31 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot9_s7 : ¬ 9 ∣ 2456 * powSum 3 19 * powSum 19 e4 * powSum 31 e5 * powSum p6 e6 * powSum p7 e7) :
    checkW7 (Nat.beq ((2456 * powSum 3 19 * powSum 19 e4 * powSum 31 e5 * powSum p6 e6 * powSum p7 e7) % 3) 0) p7
      (3 ^ 19 * 7 * 17 ^ 2 * 19 ^ e4 * 31 ^ e5 * p6 ^ e6 * p7 ^ e7)
      (2456 * powSum 3 19 * powSum 19 e4 * powSum 31 e5 * powSum p6 e6 * powSum p7 e7) = true := by
  rcases he4_or with rfl | rfl | rfl | rfl | rfl | rfl
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 ^ 19 * 7 * 17 ^ 2 * 19 ^ 1 * 31 ^ 1 = 1384889164219449 := by norm_num
      have hs : 2456 * powSum 3 19 * powSum 19 1 * powSum 31 1 = 2740333595648000 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case_cap (has3 := false) (w5 := 1384889164219449) (s5 := 2740333595648000) (lo6 := 61) (ub6 := 128)
        hp6 hp7 hp8 hp6_lo hp6_cap hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t19_1_1_p6 hp6 hp6_lo hp6_cap)
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 42931564090802919 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 19 * 7 * 17 ^ 2 * 19 ^ 1 * 31 ^ 2 = 42931564090802919 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 1330878486814890489 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 19 * 7 * 17 ^ 2 * 19 ^ 1 * 31 ^ 3 = 1330878486814890489 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 41257233091261605159 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 19 * 7 * 17 ^ 2 * 19 ^ 1 * 31 ^ 4 = 41257233091261605159 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 39648201000702402557799 * 61 * 63 * 65 ≤ n := by
        rw [hn_eq, show 3 ^ 19 * 7 * 17 ^ 2 * 19 ^ 1 * 31 ^ 6 = 39648201000702402557799 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he5_ge : 1 ≤ e5 := by rcases he5_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h5 : 31 ^ 1 ≤ 31 ^ e5 := Nat.pow_le_pow_right (by decide : 0 < 31) he5_ge
    have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 26312894120169531 * 61 * 63 * 65 ≤ n := by
      rw [hn_eq]
      have hm : 26312894120169531 ≤ 3 ^ 19 * 7 * 17 ^ 2 * 19 ^ 2 * 31 ^ e5 := by
        rw [show 26312894120169531 = 3 ^ 19 * 7 * 17 ^ 2 * 19 ^ 2 * 31 ^ 1 by norm_num]
        exact Nat.mul_le_mul_left _ h5
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he5_ge : 1 ≤ e5 := by rcases he5_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h5 : 31 ^ 1 ≤ 31 ^ e5 := Nat.pow_le_pow_right (by decide : 0 < 31) he5_ge
    have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 499944988283221089 * 61 * 63 * 65 ≤ n := by
      rw [hn_eq]
      have hm : 499944988283221089 ≤ 3 ^ 19 * 7 * 17 ^ 2 * 19 ^ 3 * 31 ^ e5 := by
        rw [show 499944988283221089 = 3 ^ 19 * 7 * 17 ^ 2 * 19 ^ 3 * 31 ^ 1 by norm_num]
        exact Nat.mul_le_mul_left _ h5
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he5_ge : 1 ≤ e5 := by rcases he5_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h5 : 31 ^ 1 ≤ 31 ^ e5 := Nat.pow_le_pow_right (by decide : 0 < 31) he5_ge
    have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 9498954777381200691 * 61 * 63 * 65 ≤ n := by
      rw [hn_eq]
      have hm : 9498954777381200691 ≤ 3 ^ 19 * 7 * 17 ^ 2 * 19 ^ 4 * 31 ^ e5 := by
        rw [show 9498954777381200691 = 3 ^ 19 * 7 * 17 ^ 2 * 19 ^ 4 * 31 ^ 1 by norm_num]
        exact Nat.mul_le_mul_left _ h5
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he5_ge : 1 ≤ e5 := by rcases he5_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h5 : 31 ^ 1 ≤ 31 ^ e5 := Nat.pow_le_pow_right (by decide : 0 < 31) he5_ge
    have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 180480140770242813129 * 61 * 63 * 65 ≤ n := by
      rw [hn_eq]
      have hm : 180480140770242813129 ≤ 3 ^ 19 * 7 * 17 ^ 2 * 19 ^ 5 * 31 ^ e5 := by
        rw [show 180480140770242813129 = 3 ^ 19 * 7 * 17 ^ 2 * 19 ^ 5 * 31 ^ 1 by norm_num]
        exact Nat.mul_le_mul_left _ h5
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he5_ge : 1 ≤ e5 := by rcases he5_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h5 : 31 ^ 1 ≤ 31 ^ e5 := Nat.pow_le_pow_right (by decide : 0 < 31) he5_ge
    have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 3429122674634613449451 * 61 * 63 * 65 ≤ n := by
      rw [hn_eq]
      have hm : 3429122674634613449451 ≤ 3 ^ 19 * 7 * 17 ^ 2 * 19 ^ 6 * 31 ^ e5 := by
        rw [show 3429122674634613449451 = 3 ^ 19 * 7 * 17 ^ 2 * 19 ^ 6 * 31 ^ 1 by norm_num]
        exact Nat.mul_le_mul_left _ h5
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])


lemma check_all_triples {n w7 s7 e3 e4 e5 p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (he3 : 3 ≤ e3) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5)
    (he3_big : ¬ 20 ≤ e3) (he4_big : ¬ 8 ≤ e4) (he5_big : ¬ 7 ≤ e5)
    (hp6_lo : 61 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (hcase : e3 = 3 ∨ (4 ≤ e3 ∧ p6 ≤ 128))
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hw7_eq : w7 = 3 ^ e3 * 7 * 17 ^ 2 * 19 ^ e4 * 31 ^ e5 * p6 ^ e6 * p7 ^ e7)
    (hs7_eq : s7 = 2456 * powSum 3 e3 * powSum 19 e4 * powSum 31 e5 * powSum p6 e6 * powSum p7 e7)
    (hn_eq : n = 3 ^ e3 * 7 * 17 ^ 2 * 19 ^ e4 * 31 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (hdef5 : 2456 * powSum 3 e3 * powSum 19 e4 * powSum 31 e5 < 2 * (3 ^ e3 * 7 * 17 ^ 2 * 19 ^ e4 * 31 ^ e5))
    (hdef6 : 2456 * powSum 3 e3 * powSum 19 e4 * powSum 31 e5 * powSum p6 e6 < 2 * (3 ^ e3 * 7 * 17 ^ 2 * 19 ^ e4 * 31 ^ e5 * p6 ^ e6))
    (hdef7 : s7 < 2 * w7)
    (hab_raw : 2 * (w7 * p8 ^ e8) < s7 * powSum p8 e8)
    (hnot9_s7 : ¬ 9 ∣ s7)
    (hnot17_s7 : ¬ 17 ∣ s7)
    (hnot19_s7 : ¬ 19 ∣ s7)
    (hnot31_s7 : ¬ 31 ∣ s7) :
    checkW7 (Nat.beq (s7 % 3) 0) p7 w7 s7 = true := by
  subst hw7_eq hs7_eq
  have he3_ne15 : e3 ≠ 15 := by
    rintro rfl; have hq : 17 ∣ powSum 3 15 := ⟨1266080, by simp only [powSum]⟩
    exact hnot17_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq _) _) _) _) _)
  have he3_ne17 : e3 ≠ 17 := by
    rintro rfl; have hq : 19 ∣ powSum 3 17 := ⟨10195276, by simp only [powSum]⟩
    exact hnot19_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq _) _) _) _) _)
  have he4_ne7 : e4 ≠ 7 := by
    rintro rfl; have hq : 17 ∣ powSum 19 7 := ⟨55501840, by simp only [powSum]⟩
    exact hnot17_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq _) _) _) _)
  have he5_ne5 : e5 ≠ 5 := by
    rintro rfl; have hq : 19 ∣ powSum 31 5 := ⟨1557024, by simp only [powSum]⟩
    exact hnot19_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq _) _) _)
  have he4_or : e4 = 1 ∨ e4 = 2 ∨ e4 = 3 ∨ e4 = 4 ∨ e4 = 5 ∨ e4 = 6 := split_e4 he4 he4_big he4_ne7
  have he5_or : e5 = 1 ∨ e5 = 2 ∨ e5 = 3 ∨ e5 = 4 ∨ e5 = 6 := split_e5 he5 he5_big he5_ne5
  have he3_or : e3 = 3 ∨ e3 = 4 ∨ e3 = 5 ∨ e3 = 6 ∨ e3 = 7 ∨ e3 = 8 ∨ e3 = 9 ∨ e3 = 10 ∨ e3 = 11 ∨ e3 = 12 ∨ e3 = 13 ∨ e3 = 14 ∨ e3 = 16 ∨ e3 = 18 ∨ e3 = 19 := split_e3 he3 he3_big he3_ne15 he3_ne17
  rcases he3_or with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact check_e3_3 hsize hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8 he4_or he5_or hn_eq hdef5 hdef6 hdef7 hab_raw hnot9_s7
  · have hp6_cap : p6 ≤ 128 := hcase.elim (fun h => by omega) (fun h => h.2)
    exact check_e3_4 hsize hp6 hp7 hp8 hp6_lo hp67 hp78 hp6_cap he6 he7 he8 he4_or he5_or hn_eq hdef5 hdef6 hdef7 hab_raw hnot9_s7
  · have hp6_cap : p6 ≤ 128 := hcase.elim (fun h => by omega) (fun h => h.2)
    exact check_e3_5 hsize hp6 hp7 hp8 hp6_lo hp67 hp78 hp6_cap he6 he7 he8 he4_or he5_or hn_eq hdef5 hdef6 hdef7 hab_raw hnot9_s7
  · have hp6_cap : p6 ≤ 128 := hcase.elim (fun h => by omega) (fun h => h.2)
    exact check_e3_6 hsize hp6 hp7 hp8 hp6_lo hp67 hp78 hp6_cap he6 he7 he8 he4_or he5_or hn_eq hdef5 hdef6 hdef7 hab_raw hnot9_s7
  · have hp6_cap : p6 ≤ 128 := hcase.elim (fun h => by omega) (fun h => h.2)
    exact check_e3_7 hsize hp6 hp7 hp8 hp6_lo hp67 hp78 hp6_cap he6 he7 he8 he4_or he5_or hn_eq hdef5 hdef6 hdef7 hab_raw hnot9_s7
  · have hp6_cap : p6 ≤ 128 := hcase.elim (fun h => by omega) (fun h => h.2)
    exact check_e3_8 hsize hp6 hp7 hp8 hp6_lo hp67 hp78 hp6_cap he6 he7 he8 he4_or he5_or hn_eq hdef5 hdef6 hdef7 hab_raw hnot9_s7
  · have hp6_cap : p6 ≤ 128 := hcase.elim (fun h => by omega) (fun h => h.2)
    exact check_e3_9 hsize hp6 hp7 hp8 hp6_lo hp67 hp78 hp6_cap he6 he7 he8 he4_or he5_or hn_eq hdef5 hdef6 hdef7 hab_raw hnot9_s7
  · have hp6_cap : p6 ≤ 128 := hcase.elim (fun h => by omega) (fun h => h.2)
    exact check_e3_10 hsize hp6 hp7 hp8 hp6_lo hp67 hp78 hp6_cap he6 he7 he8 he4_or he5_or hn_eq hdef5 hdef6 hdef7 hab_raw hnot9_s7
  · have hp6_cap : p6 ≤ 128 := hcase.elim (fun h => by omega) (fun h => h.2)
    exact check_e3_11 hsize hp6 hp7 hp8 hp6_lo hp67 hp78 hp6_cap he6 he7 he8 he4_or he5_or hn_eq hdef5 hdef6 hdef7 hab_raw hnot9_s7
  · have hp6_cap : p6 ≤ 128 := hcase.elim (fun h => by omega) (fun h => h.2)
    exact check_e3_12 hsize hp6 hp7 hp8 hp6_lo hp67 hp78 hp6_cap he6 he7 he8 he4_or he5_or hn_eq hdef5 hdef6 hdef7 hab_raw hnot9_s7
  · have hp6_cap : p6 ≤ 128 := hcase.elim (fun h => by omega) (fun h => h.2)
    exact check_e3_13 hsize hp6 hp7 hp8 hp6_lo hp67 hp78 hp6_cap he6 he7 he8 he4_or he5_or hn_eq hdef5 hdef6 hdef7 hab_raw hnot9_s7
  · have hp6_cap : p6 ≤ 128 := hcase.elim (fun h => by omega) (fun h => h.2)
    exact check_e3_14 hsize hp6 hp7 hp8 hp6_lo hp67 hp78 hp6_cap he6 he7 he8 he4_or he5_or hn_eq hdef5 hdef6 hdef7 hab_raw hnot9_s7
  · have hp6_cap : p6 ≤ 128 := hcase.elim (fun h => by omega) (fun h => h.2)
    exact check_e3_16 hsize hp6 hp7 hp8 hp6_lo hp67 hp78 hp6_cap he6 he7 he8 he4_or he5_or hn_eq hdef5 hdef6 hdef7 hab_raw hnot9_s7
  · have hp6_cap : p6 ≤ 128 := hcase.elim (fun h => by omega) (fun h => h.2)
    exact check_e3_18 hsize hp6 hp7 hp8 hp6_lo hp67 hp78 hp6_cap he6 he7 he8 he4_or he5_or hn_eq hdef5 hdef6 hdef7 hab_raw hnot9_s7
  · have hp6_cap : p6 ≤ 128 := hcase.elim (fun h => by omega) (fun h => h.2)
    exact check_e3_19 hsize hp6 hp7 hp8 hp6_lo hp67 hp78 hp6_cap he6 he7 he8 he4_or he5_or hn_eq hdef5 hdef6 hdef7 hab_raw hnot9_s7

/- ## Section 5: `CovBad BAD3213` lifting up to `w7` and `n` -/

lemma coprime_3_7_17_gt17 {q : ℕ} (e3 : ℕ) (hq : q.Prime) (hq17 : 17 < q) :
    Nat.Coprime (3 ^ e3 * 7 * 17 ^ 2) q :=
  Nat.Coprime.mul_left (Nat.Coprime.mul_left
    (coprime_pow_prime_of_lt Nat.prime_three hq (by omega))
    ((Nat.coprime_primes (by decide) hq).mpr (by omega)))
    (coprime_pow_prime_of_lt (by decide) hq hq17)

lemma coprime_w5_gt_p5 {q : ℕ} (e3 e4 e5 : ℕ) (hq : q.Prime) (hqp : 31 < q) :
    Nat.Coprime (3 ^ e3 * 7 * 17 ^ 2 * 19 ^ e4 * 31 ^ e5) q :=
  Nat.Coprime.mul_left (Nat.Coprime.mul_left
    (coprime_3_7_17_gt17 e3 hq (by omega))
    (coprime_pow_prime_of_lt (by decide) hq (by omega)))
    (coprime_pow_prime_of_lt (by decide) hq hqp)

lemma covBad_of_w7 {n e3 e4 e5 p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT)
    (he3 : 3 ≤ e3) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5)
    (hp6 : p6.Prime) (hp7 : p7.Prime) (_hp8 : p8.Prime)
    (hp6_lo : 61 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hn_eq : n = 3 ^ e3 * 7 * 17 ^ 2 * 19 ^ e4 * 31 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) :
    ∃ U7, CovBad BAD3213 (3 ^ e3 * 7 * 17 ^ 2 * 19 ^ e4 * 31 ^ e5 * p6 ^ e6 * p7 ^ e7) U7 ∧
      78 * (3 ^ e3 * 7 * 17 ^ 2 * 19 ^ e4 * 31 ^ e5 * p6 ^ e6 * p7 ^ e7) ≤ 100 * U7 := by
  set w3 := 3 ^ e3 * 7 * 17 ^ 2
  set U3 := 3 ^ (e3 - 3) * 42891
  have hcov3 : CovBad BAD3213 w3 U3 := covBad_lift_54621_e3 e3 he3
  have hw3_pos : 0 < w3 := Nat.mul_pos (Nat.mul_pos (pow_pos (by decide) e3) (by decide)) (by decide)
  have hU3_ge : 42891 ≤ U3 := Nat.le_mul_of_pos_left 42891 (pow_pos (by decide) _)
  have hrat3 : 78 * w3 ≤ 100 * U3 := by
    have hbase : 78 * 54621 ≤ 100 * 42891 := by norm_num
    have h1 := Nat.mul_le_mul_left (3 ^ (e3 - 3)) hbase
    have hm : 3 ^ (e3 - 3) * 54621 = w3 := by
      have hpow : 3 ^ (e3 - 3) * 3 ^ 3 = 3 ^ e3 := by rw [← pow_add, Nat.sub_add_cancel he3]
      calc 3 ^ (e3 - 3) * 54621 = (3 ^ (e3 - 3) * 3 ^ 3) * 7 * 17 ^ 2 := by ring
        _ = 3 ^ e3 * 7 * 17 ^ 2 := by rw [hpow]
    have hl : 3 ^ (e3 - 3) * (78 * 54621) = 78 * w3 := by rw [← hm]; ring
    have hr : 3 ^ (e3 - 3) * (100 * 42891) = 100 * U3 := by dsimp only [U3]; ring
    linarith only [h1, hl, hr]
  have hcov4 := covBad_lift_new_prime_pow (by decide : Nat.Prime 19) hw3_pos
    (coprime_3_7_17_gt17 e3 (by decide) (by decide)) hcov3 bad_le_3213 bad_run_3213
    (by linarith only [hU3_ge] : (2 + 1) * 19 + 23 ≤ U3) e4
  set w4 := w3 * 19 ^ e4
  set U4 := 19 ^ e4 * U3
  have hw4_pos : 0 < w4 := Nat.mul_pos hw3_pos (pow_pos (by decide) e4)
  have h4p : 19 ≤ 19 ^ e4 := Nat.le_self_pow (Nat.ne_of_gt he4) 19
  have hU4_ge : 19 * 42891 ≤ U4 := Nat.mul_le_mul h4p hU3_ge
  have hrat4 : 78 * w4 ≤ 100 * U4 := by
    have h1 := Nat.mul_le_mul_left (19 ^ e4) hrat3
    linarith only [h1, show 19 ^ e4 * (78 * w3) = 78 * w4 by dsimp [w4]; ring,
      show 19 ^ e4 * (100 * U3) = 100 * U4 by dsimp [U4]; ring]
  have hcop45p : Nat.Coprime w4 31 :=
    Nat.Coprime.mul_left (coprime_3_7_17_gt17 e3 (by decide) (by decide))
      (coprime_pow_prime_of_lt (by decide) (by decide) (by decide))
  have hcov5 := covBad_lift_new_prime_pow (by decide : Nat.Prime 31) hw4_pos hcop45p hcov4
    bad_le_3213 bad_run_3213 (by linarith only [hU4_ge] : (2 + 1) * 31 + 23 ≤ U4) e5
  set w5 := w4 * 31 ^ e5
  set U5 := 31 ^ e5 * U4
  have hw5_pos : 0 < w5 := Nat.mul_pos hw4_pos (pow_pos (by decide) e5)
  have hrat5 : 78 * w5 ≤ 100 * U5 := by
    have h1 := Nat.mul_le_mul_left (31 ^ e5) hrat4
    linarith only [h1, show 31 ^ e5 * (78 * w4) = 78 * w5 by dsimp [w5]; ring,
      show 31 ^ e5 * (100 * U4) = 100 * U5 by dsimp [U5]; ring]
  have h5p : 31 ≤ 31 ^ e5 := Nat.le_self_pow (Nat.ne_of_gt he5) 31
  have hw5_ge : 32171769 ≤ w5 := by
    have h3p : 3 ^ 3 ≤ 3 ^ e3 := Nat.pow_le_pow_right (by decide : 0 < 3) he3
    have h1 : 3 ^ 3 * 7 * 17 ^ 2 * 19 * 31 ≤ w5 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right (17 ^ 2) (Nat.mul_le_mul_right 7 h3p)) h4p) h5p
    have h2 : 32171769 = 3 ^ 3 * 7 * 17 ^ 2 * 19 * 31 := by norm_num
    rw [h2]; exact h1
  have hU5_ge : 25262799 ≤ U5 := by
    have h1 : 31 * (19 * 42891) ≤ U5 := Nat.mul_le_mul h5p hU4_ge
    have h2 : 25262799 = 31 * (19 * 42891) := by norm_num
    rw [h2]; exact h1
  set w6 := w5 * p6 ^ e6
  have hw6_pos : 0 < w6 := Nat.mul_pos hw5_pos (pow_pos hp6.pos e6)
  have hcop56p : Nat.Coprime w5 p6 := coprime_w5_gt_p5 e3 e4 e5 hp6 (by linarith only [hp6_lo])
  have hcop67p : Nat.Coprime w6 p7 :=
    Nat.Coprime.mul_left (coprime_w5_gt_p5 e3 e4 e5 hp7 (by linarith only [hp6_lo, hp67]))
      (coprime_pow_prime_of_lt hp6 hp7 (by linarith only [hp67]))
  have hp6_lt : p6 < 32000 := by
    by_contra hge
    have hge' : 32000 ≤ p6 := not_lt.mp hge
    have h1 : 32000 ≤ p6 ^ e6 := le_trans hge' (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h2 : 32000 ≤ p7 ^ e7 := le_trans (by linarith only [hge', hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h3 : 32000 ≤ p8 ^ e8 := le_trans (by linarith only [hge', hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have h4 : 32171769 * 32000 * 32000 * 32000 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hw5_ge h1) h2) h3
    exact absurd (lt_of_le_of_lt h4 hsize) (by norm_num [LIMIT])
  have hstep6 : (2 + 1) * p6 + 23 ≤ U5 := by linarith only [hp6_lt, hU5_ge]
  have hcov6 := covBad_lift_new_prime_pow hp6 hw5_pos hcop56p hcov5 bad_le_3213 bad_run_3213 hstep6 e6
  set U6 := p6 ^ e6 * U5
  have hrat6 : 78 * w6 ≤ 100 * U6 := by
    have h1 := Nat.mul_le_mul_left (p6 ^ e6) hrat5
    linarith only [h1, show p6 ^ e6 * (78 * w5) = 78 * w6 by dsimp [w6]; ring,
      show p6 ^ e6 * (100 * U5) = 100 * U6 by dsimp [U6]; ring]
  have hw6_ge : 1962477909 ≤ w6 := by
    have h1 : 32171769 * 61 ≤ w6 :=
      Nat.mul_le_mul hw5_ge (le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6))
    have h2 : 1962477909 = 32171769 * 61 := by norm_num
    rw [h2]; exact h1
  have hp7_lt : p7 < 720000 := by
    by_contra hge
    have hge' : 720000 ≤ p7 := not_lt.mp hge
    have h1 : 720000 ≤ p7 ^ e7 := le_trans hge' (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h2 : 720000 ≤ p8 ^ e8 := le_trans (by linarith only [hge', hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have h3 : 1962477909 * 720000 * 720000 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul hw6_ge h1) h2
    exact absurd (lt_of_le_of_lt h3 hsize) (by norm_num [LIMIT])
  have hstep7 : (2 + 1) * p7 + 23 ≤ U6 := by linarith only [hw6_ge, hrat6, hp7_lt]
  have hcov7 := covBad_lift_new_prime_pow hp7 hw6_pos hcop67p hcov6 bad_le_3213 bad_run_3213 hstep7 e7
  set U7 := p7 ^ e7 * U6
  have hrat7 : 78 * (w6 * p7 ^ e7) ≤ 100 * U7 := by
    have h1 := Nat.mul_le_mul_left (p7 ^ e7) hrat6
    linarith only [h1, show p7 ^ e7 * (78 * w6) = 78 * (w6 * p7 ^ e7) by ring,
      show p7 ^ e7 * (100 * U6) = 100 * U7 by dsimp [U7]; ring]
  exact ⟨U7, hcov7, hrat7⟩

lemma powSum_mul_sub_lt (p : ℕ) (hp : 1 < p) : ∀ e, (p - 1) * powSum p e < p * p ^ e
  | 0 => by simp [powSum]; omega
  | e + 1 => by
    have ih := powSum_mul_sub_lt p hp e
    rw [powSum, pow_succ]
    have hmul : (p - 1) * (powSum p e * p + 1) = (p - 1) * powSum p e * p + (p - 1) := by ring
    have hstep : (p - 1) * powSum p e * p + p ≤ p * p ^ e * p := by
      have : ((p - 1) * powSum p e + 1) * p ≤ (p * p ^ e) * p :=
        Nat.mul_le_mul_right p ih
      linarith only [this, show ((p - 1) * powSum p e + 1) * p = (p - 1) * powSum p e * p + p by ring]
    have hrhs : p * (p ^ e * p) = p * p ^ e * p := by ring
    omega

lemma d7_mul_p8_lt {w7 s7 p8 e8 : ℕ} (hp8 : 1 < p8) (hdef7 : s7 < 2 * w7)
    (hab : 2 * (w7 * p8 ^ e8) < s7 * powSum p8 e8) :
    (2 * w7 - s7) * p8 < 2 * w7 := by
  have hps : (p8 - 1) * powSum p8 e8 < p8 * p8 ^ e8 := powSum_mul_sub_lt p8 hp8 e8
  have h1 : (p8 - 1) * (2 * (w7 * p8 ^ e8)) < (p8 - 1) * (s7 * powSum p8 e8) :=
    Nat.mul_lt_mul_of_pos_left hab (by omega)
  have h2 : (p8 - 1) * (s7 * powSum p8 e8) = s7 * ((p8 - 1) * powSum p8 e8) := by ring
  have h3 : s7 * ((p8 - 1) * powSum p8 e8) ≤ s7 * (p8 * p8 ^ e8) :=
    Nat.mul_le_mul_left s7 (le_of_lt hps)
  have h4 : (2 * w7 * (p8 - 1)) * p8 ^ e8 < (s7 * p8) * p8 ^ e8 := by
    have ha : (2 * w7 * (p8 - 1)) * p8 ^ e8 = (p8 - 1) * (2 * (w7 * p8 ^ e8)) := by ring
    have hb : (s7 * p8) * p8 ^ e8 = s7 * (p8 * p8 ^ e8) := by ring
    omega
  have h5 : 2 * w7 * (p8 - 1) < s7 * p8 := lt_of_mul_lt_mul_right h4 (Nat.zero_le _)
  have h6 : 2 * w7 * (p8 - 1) + 2 * w7 = 2 * w7 * p8 := by
    have : (p8 - 1) + 1 = p8 := by omega
    calc 2 * w7 * (p8 - 1) + 2 * w7 = 2 * w7 * ((p8 - 1) + 1) := by ring
      _ = 2 * w7 * p8 := by rw [this]
  have h7 : (2 * w7 - s7) * p8 + s7 * p8 = 2 * w7 * p8 := by
    have : (2 * w7 - s7) + s7 = 2 * w7 := by omega
    calc (2 * w7 - s7) * p8 + s7 * p8 = ((2 * w7 - s7) + s7) * p8 := by ring
      _ = 2 * w7 * p8 := by rw [this]
  omega

lemma d7_cases_of_le7 {w s : ℕ} (hodd : Odd w) (h4 : 4 ∣ s) (hdef : s < 2 * w) (hle : ¬ 8 ≤ 2 * w - s) :
    2 * w - s = 2 ∨ 2 * w - s = 6 := by
  rcases hodd with ⟨k, rfl⟩
  rcases h4 with ⟨m, rfl⟩
  omega

lemma excess_mod4_of_odd {n sn : ℕ} (hodd : Odd n) (h4 : 4 ∣ sn) (hlt : 2 * n < sn) :
    (sn - 2 * n) % 4 = 2 := by
  rcases hodd with ⟨k, rfl⟩
  rcases h4 with ⟨m, rfl⟩
  omega

lemma lt_div4_of_mul8 {w d p : ℕ} (hd : 8 ≤ d) (hlt : d * p < 2 * w) : 4 * p < w := by
  have h1 : 8 * p ≤ d * p := Nat.mul_le_mul_right p hd
  omega

/- ## Section 6: Main assembly for `3213_31_H1_conn` -/

lemma main_factored {n e3 e4 e5 p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hab_n : n.Abundant) (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (he3 : 3 ≤ e3) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5)
    (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 61 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (hcase : e3 = 3 ∨ (4 ≤ e3 ∧ p6 ≤ 128))
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hn_eq : n = 3 ^ e3 * 7 * 17 ^ 2 * 19 ^ e4 * 31 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) :
    n.Pseudoperfect := by
  by_cases he3_big : 20 ≤ e3
  · exfalso
    have h3 : 3 ^ 20 ≤ 3 ^ e3 := Nat.pow_le_pow_right (by decide : 0 < 3) he3_big
    have h4 : 19 ≤ 19 ^ e4 := Nat.le_self_pow (Nat.ne_of_gt he4) 19
    have h5 : 31 ≤ 31 ^ e5 := Nat.le_self_pow (Nat.ne_of_gt he5) 31
    have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 3 ^ 20 * 7 * 17 ^ 2 * 19 * 31 * 61 * 63 * 65 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_right (17 ^ 2) (Nat.mul_le_mul_right 7 h3)) h4) h5) h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  by_cases he4_big : 8 ≤ e4
  · exfalso
    have h3 : 3 ^ 3 ≤ 3 ^ e3 := Nat.pow_le_pow_right (by decide : 0 < 3) he3
    have h4 : 19 ^ 8 ≤ 19 ^ e4 := Nat.pow_le_pow_right (by decide : 0 < 19) he4_big
    have h5 : 31 ≤ 31 ^ e5 := Nat.le_self_pow (Nat.ne_of_gt he5) 31
    have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 3 ^ 3 * 7 * 17 ^ 2 * 19 ^ 8 * 31 * 61 * 63 * 65 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_right (17 ^ 2) (Nat.mul_le_mul_right 7 h3)) h4) h5) h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  by_cases he5_big : 7 ≤ e5
  · exfalso
    have h3 : 3 ^ 3 ≤ 3 ^ e3 := Nat.pow_le_pow_right (by decide : 0 < 3) he3
    have h4 : 19 ≤ 19 ^ e4 := Nat.le_self_pow (Nat.ne_of_gt he4) 19
    have h5 : 31 ^ 7 ≤ 31 ^ e5 := Nat.pow_le_pow_right (by decide : 0 < 31) he5_big
    have h6 : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 65 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 3 ^ 3 * 7 * 17 ^ 2 * 19 * 31 ^ 7 * 61 * 63 * 65 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_right (17 ^ 2) (Nat.mul_le_mul_right 7 h3)) h4) h5) h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  set w5 := 3 ^ e3 * 7 * 17 ^ 2 * 19 ^ e4 * 31 ^ e5
  set s5 := 2456 * powSum 3 e3 * powSum 19 e4 * powSum 31 e5
  set w6 := w5 * p6 ^ e6
  set w7 := w6 * p7 ^ e7
  set s6 := s5 * powSum p6 e6
  set s7 := s6 * powSum p7 e7
  have hw5_pos : 0 < w5 :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos (by decide) e3) (by decide)) (by decide))
      (pow_pos (by decide) e4)) (pow_pos (by decide) e5)
  have hw6_pos : 0 < w6 := Nat.mul_pos hw5_pos (pow_pos hp6.pos e6)
  have hw7_pos : 0 < w7 := Nat.mul_pos hw6_pos (pow_pos hp7.pos e7)
  have hcop56p : Nat.Coprime w5 p6 := coprime_w5_gt_p5 e3 e4 e5 hp6 (by linarith only [hp6_lo])
  have hcop56 : Nat.Coprime w5 (p6 ^ e6) := hcop56p.pow_right e6
  have hcop67p : Nat.Coprime w6 p7 :=
    Nat.Coprime.mul_left (coprime_w5_gt_p5 e3 e4 e5 hp7 (by linarith only [hp6_lo, hp67]))
      (coprime_pow_prime_of_lt hp6 hp7 (by linarith only [hp67]))
  have hcop67 : Nat.Coprime w6 (p7 ^ e7) := hcop67p.pow_right e7
  have hcop78p : Nat.Coprime w7 p8 :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left (coprime_w5_gt_p5 e3 e4 e5 hp8 (by linarith only [hp6_lo, hp67, hp78]))
      (coprime_pow_prime_of_lt hp6 hp8 (by linarith only [hp67, hp78])))
      (coprime_pow_prime_of_lt hp7 hp8 (by linarith only [hp78]))
  have hcop78 : Nat.Coprime w7 (p8 ^ e8) := hcop78p.pow_right e8
  have hsig5 : sigma 1 w5 = s5 := by
    have hc1 : Nat.Coprime (3 ^ e3) 7 := coprime_pow_prime_of_lt Nat.prime_three (by decide) (by decide)
    have hc2 : Nat.Coprime (3 ^ e3 * 7) (17 ^ 2) :=
      (Nat.Coprime.mul_left (coprime_pow_prime_of_lt Nat.prime_three (by decide) (by decide))
        ((Nat.coprime_primes (by decide) (by decide)).mpr (by decide))).pow_right 2
    have hc3 : Nat.Coprime (3 ^ e3 * 7 * 17 ^ 2) (19 ^ e4) :=
      (coprime_3_7_17_gt17 e3 (by decide) (by decide)).pow_right e4
    have hc4 : Nat.Coprime (3 ^ e3 * 7 * 17 ^ 2 * 19 ^ e4) (31 ^ e5) :=
      (Nat.Coprime.mul_left (coprime_3_7_17_gt17 e3 (by decide) (by decide))
        (coprime_pow_prime_of_lt (by decide) (by decide) (by decide))).pow_right e5
    dsimp only [w5, s5]
    rw [sigma_mul_coprime hc4, sigma_mul_coprime hc3, sigma_mul_coprime hc2, sigma_mul_coprime hc1]
    have h7 : sigma 1 7 = 8 := by
      have := (powSum_eq_sigma (by decide : Nat.Prime 7) 1).symm
      simpa [powSum] using this
    have h17 : sigma 1 (17 ^ 2) = 307 := by
      have := (powSum_eq_sigma (by decide : Nat.Prime 17) 2).symm
      simpa [powSum] using this
    rw [h7, h17, ← powSum_eq_sigma Nat.prime_three,
      ← powSum_eq_sigma (by decide : Nat.Prime 19), ← powSum_eq_sigma (by decide : Nat.Prime 31)]
    ring
  have hsig6 : sigma 1 w6 = s6 := by dsimp only [w6, s6]; rw [sigma_mul_coprime hcop56, hsig5, powSum_eq_sigma hp6]
  have hsig7 : sigma 1 w7 = s7 := by dsimp only [w7, s7]; rw [sigma_mul_coprime hcop67, hsig6, powSum_eq_sigma hp7]
  have hsig_n : sigma 1 n = s7 * powSum p8 e8 := by rw [hn_eq, sigma_mul_coprime hcop78, hsig7, powSum_eq_sigma hp8]
  have hdef_of_fac : ∀ {a b : ℕ}, 0 < a → 1 < b → n = a * b → sigma 1 a < 2 * a := by
    intro a b ha hb heq
    apply deficient_sigma_lt (hprim a (Nat.mem_properDivisors.mpr ⟨⟨b, heq⟩, ?_⟩))
    rw [heq]; exact lt_mul_of_one_lt_right ha hb
  have hgt1_pow : ∀ {p e : ℕ}, 1 < p → 1 ≤ e → 1 < p ^ e := fun {p _e} hp he =>
    lt_of_lt_of_le hp (Nat.le_self_pow (Nat.ne_of_gt he) p)
  have hgt1_mul : ∀ {a b : ℕ}, 1 < a → 1 < b → 1 < a * b := fun ha hb =>
    lt_trans ha (lt_mul_of_one_lt_right (by omega) hb)
  have hdef5 : s5 < 2 * w5 := by
    rw [← hsig5]; exact hdef_of_fac hw5_pos
      (hgt1_mul (hgt1_mul (hgt1_pow hp6.one_lt he6) (hgt1_pow hp7.one_lt he7)) (hgt1_pow hp8.one_lt he8))
      (by rw [hn_eq]; ring)
  have hdef6 : s6 < 2 * w6 := by
    rw [← hsig6]; exact hdef_of_fac hw6_pos
      (hgt1_mul (hgt1_pow hp7.one_lt he7) (hgt1_pow hp8.one_lt he8)) (by rw [hn_eq]; ring)
  have hdef7 : s7 < 2 * w7 := by
    rw [← hsig7]; exact hdef_of_fac hw7_pos (hgt1_pow hp8.one_lt he8) hn_eq
  have hdef_prev8 : ∀ j, j < e8 → s7 * powSum p8 j < 2 * (w7 * p8 ^ j) := by
    intro j hj
    have hsigj : sigma 1 (w7 * p8 ^ j) = s7 * powSum p8 j := by
      rw [sigma_mul_coprime (hcop78p.pow_right j), hsig7, powSum_eq_sigma hp8]
    rw [← hsigj]
    apply deficient_sigma_lt (hprim (w7 * p8 ^ j) (Nat.mem_properDivisors.mpr ⟨?_, ?_⟩))
    · rw [hn_eq]; exact Nat.mul_dvd_mul_left w7 (Nat.pow_dvd_pow p8 (le_of_lt hj))
    · rw [hn_eq]; exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right hp8.one_lt hj) hw7_pos
  have hab_raw : 2 * (w7 * p8 ^ e8) < s7 * powSum p8 e8 := by
    have h2n : 2 * n < sigma 1 n := by
      have h := hab_n
      unfold Nat.Abundant at h
      rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
      omega
    rwa [hsig_n, hn_eq] at h2n
  have h9_w7 : 9 ∣ w7 := by
    have hd : 3 ^ 2 ∣ 3 ^ e3 := Nat.pow_dvd_pow 3 (by omega)
    dsimp only [w7, w6, w5]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _) _) _) _) _
  have h3_w7 : 3 ∣ w7 := dvd_trans ⟨3, by norm_num⟩ h9_w7
  have h17_w7 : 17 ∣ w7 := by
    dsimp only [w7, w6, w5]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right ⟨17, by norm_num⟩ _) _) _) _) _
  have h19_w7 : 19 ∣ w7 := by
    have hd : 19 ∣ 19 ^ e4 := dvd_pow_self 19 (Nat.ne_of_gt he4)
    dsimp only [w7, w6, w5]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _) _) _
  have h31_w7 : 31 ∣ w7 := by
    have hd : 31 ∣ 31 ^ e5 := dvd_pow_self 31 (Nat.ne_of_gt he5)
    dsimp only [w7, w6, w5]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _) _
  have hodd_w7 : Odd w7 := by
    have hp6_odd : Odd p6 := hp6.odd_of_ne_two (by linarith only [hp6_lo])
    have hp7_odd : Odd p7 := hp7.odd_of_ne_two (by linarith only [hp6_lo, hp67])
    dsimp only [w7, w6, w5]
    exact (((((((by decide : Odd 3).pow).mul (by decide)).mul (by decide : Odd (17 ^ 2))).mul
      ((by decide : Odd 19).pow)).mul ((by decide : Odd 31).pow)).mul hp6_odd.pow).mul hp7_odd.pow
  have hodd_n : Odd n := by
    have hp8_odd : Odd p8 := hp8.odd_of_ne_two (by linarith only [hp6_lo, hp67, hp78])
    rw [hn_eq]; exact hodd_w7.mul hp8_odd.pow
  have h4_s7 : 4 ∣ s7 := by
    dsimp only [s7, s6, s5]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left ⟨614, by norm_num⟩ _) _) _) _) _
  -- Step 1: Prove `8 ≤ 2 * w7 - s7`
  have hd7_ge8 : 8 ≤ 2 * w7 - s7 := by
    by_contra hlt
    have hd7_cases : 2 * w7 - s7 = 2 ∨ 2 * w7 - s7 = 6 := d7_cases_of_le7 hodd_w7 h4_s7 hdef7 hlt
    have hnot_dvd : ∀ {q : ℕ}, q ∣ w7 → ¬ q ∣ 2 → ¬ q ∣ 6 → ¬ q ∣ s7 := by
      intro q hqw hq2 hq6 hqs
      have hqd : q ∣ 2 * w7 - s7 := Nat.dvd_sub (dvd_mul_of_dvd_right hqw 2) hqs
      rcases hd7_cases with h2 | h6
      · rw [h2] at hqd; exact hq2 hqd
      · rw [h6] at hqd; exact hq6 hqd
    have hchk := check_all_triples hsize hp6 hp7 hp8 he3 he4 he5 he3_big he4_big he5_big
      hp6_lo hp67 hp78 hcase he6 he7 he8 rfl rfl hn_eq hdef5 hdef6 hdef7 hab_raw
      (hnot_dvd h9_w7 (by decide) (by decide))
      (hnot_dvd h17_w7 (by decide) (by decide))
      (hnot_dvd h19_w7 (by decide) (by decide))
      (hnot_dvd h31_w7 (by decide) (by decide))
    exact hlt (checkW7_d7_ge8 hdef7 hchk)
  -- Step 2: Lift `CovBad BAD3213` from `w7` to `n`
  obtain ⟨U7, hcov7, hrat7⟩ := covBad_of_w7 hsize he3 he4 he5 hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8 hn_eq
  have hp8_mul : 4 * p8 < w7 := lt_div4_of_mul8 hd7_ge8 (d7_mul_p8_lt hp8.one_lt hdef7 hab_raw)
  have hw7_ge : 123636108267 ≤ w7 := by
    have h3p : 3 ^ 3 ≤ 3 ^ e3 := Nat.pow_le_pow_right (by decide : 0 < 3) he3
    have h4p : 19 ≤ 19 ^ e4 := Nat.le_self_pow (Nat.ne_of_gt he4) 19
    have h5p : 31 ≤ 31 ^ e5 := Nat.le_self_pow (Nat.ne_of_gt he5) 31
    have h6p : 61 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7p : 63 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h1 : 3 ^ 3 * 7 * 17 ^ 2 * 19 * 31 * 61 * 63 ≤ w7 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_right (17 ^ 2) (Nat.mul_le_mul_right 7 h3p)) h4p) h5p) h6p) h7p
    have h2 : 123636108267 = 3 ^ 3 * 7 * 17 ^ 2 * 19 * 31 * 61 * 63 := by norm_num
    rw [h2]; exact h1
  have hrat7' : 78 * w7 ≤ 100 * U7 := hrat7
  have hstep8 : (2 + 1) * p8 + 23 ≤ U7 := by linarith only [hp8_mul, hw7_ge, hrat7']
  have hcov_n := covBad_lift_new_prime_pow hp8 hw7_pos hcop78p hcov7 bad_le_3213 bad_run_3213 hstep8 e8
  rw [← hn_eq] at hcov_n
  set Un := p8 ^ e8 * U7
  have hrat_n : 78 * n ≤ 100 * Un := by
    have h1 := Nat.mul_le_mul_left (p8 ^ e8) hrat7'
    rw [hn_eq]
    linarith only [h1, show p8 ^ e8 * (78 * w7) = 78 * (w7 * p8 ^ e8) by ring,
      show p8 ^ e8 * (100 * U7) = 100 * Un by dsimp [Un]; ring]
  -- Step 3: Eliminate `E ∈ BAD3213`
  set E := sigma 1 n - 2 * n
  have h9E : 9 * E < n := by
    have := excess_lt_div9 hp8 (by linarith only [hp6_lo, hp67, hp78]) he8 (by rwa [hsig7]) hcop78
    rwa [← hn_eq] at this
  have hE_not_bad : E ∉ BAD3213 := by
    intro hmem
    have hE_eq : E = s7 * powSum p8 e8 - 2 * (w7 * p8 ^ e8) := by dsimp only [E]; rw [hsig_n, hn_eq]
    have h4_sn : 4 ∣ sigma 1 n := by rw [hsig_n]; exact dvd_mul_of_dvd_left h4_s7 _
    have hE_mod4 : E % 4 = 2 :=
      excess_mod4_of_odd hodd_n h4_sn (by rw [hsig_n, hn_eq]; exact hab_raw)
    have hE_cases : E = 2 ∨ E = 6 ∨ E = 14 := by
      simp only [BAD3213, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h | h | h | h | h | h
      · exact Or.inl h
      · rw [h] at hE_mod4; exact absurd hE_mod4 (by decide)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · rw [h] at hE_mod4; exact absurd hE_mod4 (by decide)
      · rw [h] at hE_mod4; exact absurd hE_mod4 (by decide)
    have hnot_sn : ∀ {q : ℕ}, q ∣ w7 → ¬ q ∣ 2 → ¬ q ∣ 6 → ¬ q ∣ 14 → ¬ q ∣ s7 * powSum p8 e8 := by
      intro q hqw hq2 hq6 hq14 hqs
      have hqn : q ∣ n := by rw [hn_eq]; exact dvd_mul_of_dvd_left hqw _
      have hqE : q ∣ E := by rw [hE_eq, ← hn_eq]; exact Nat.dvd_sub hqs (dvd_mul_of_dvd_right hqn 2)
      rcases hE_cases with h2 | h6 | h14
      · rw [h2] at hqE; exact hq2 hqE
      · rw [h6] at hqE; exact hq6 hqE
      · rw [h14] at hqE; exact hq14 hqE
    have hnot9_sn := hnot_sn h9_w7 (by decide) (by decide) (by decide)
    have hnot17_sn := hnot_sn h17_w7 (by decide) (by decide) (by decide)
    have hnot19_sn := hnot_sn h19_w7 (by decide) (by decide) (by decide)
    have hnot31_sn := hnot_sn h31_w7 (by decide) (by decide) (by decide)
    have hchk := check_all_triples hsize hp6 hp7 hp8 he3 he4 he5 he3_big he4_big he5_big
      hp6_lo hp67 hp78 hcase he6 he7 he8 rfl rfl hn_eq hdef5 hdef6 hdef7 hab_raw
      (fun h => hnot9_sn (dvd_mul_of_dvd_left h _))
      (fun h => hnot17_sn (dvd_mul_of_dvd_left h _))
      (fun h => hnot19_sn (dvd_mul_of_dvd_left h _))
      (fun h => hnot31_sn (dvd_mul_of_dvd_left h _))
    have hs7_14 : 14 < s7 := by
      have hpos : 1 ≤ powSum 3 e3 * powSum 19 e4 * powSum 31 e5 * powSum p6 e6 * powSum p7 e7 :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (powSum_pos 3 e3) (powSum_pos 19 e4))
          (powSum_pos 31 e5)) (powSum_pos p6 e6)) (powSum_pos p7 e7)
      have hmul : s7 = 2456 * (powSum 3 e3 * powSum 19 e4 * powSum 31 e5 * powSum p6 e6 * powSum p7 e7) := by
        dsimp only [s7, s6, s5]; ring
      linarith only [hpos, hmul]
    rw [hE_eq] at hE_cases
    exact checkW7_elim_sound hp8 (by linarith only [hp78]) (by linarith only [hp6_lo, hp67, hp78]) he8 hs7_14 hdef7 (hn_eq ▸ hsize) hab_raw hdef_prev8
      h3_w7 hnot9_sn hchk hE_cases
  obtain ⟨T, hT_sub, hT_sum⟩ := hcov_n E ⟨by linarith only [h9E, hrat_n], hE_not_bad⟩
  exact pseudoperfect_of_excess_subset hab_n hT_sub hT_sum

theorem main : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1.H1 := by
  intro h_cov xs ys ⟨hxs, hys_fold, hys_len⟩ hpc n hsize hweird hprim
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨x1, xs1, ⟨hx1_pr, hx1p, hx1_le, _⟩, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨x2, xs2, ⟨hx2_pr, hx2p, hx2_le, hx2e⟩, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨x3, xs3, ⟨hx3_pr, hx3p, hx3_le, hx3e⟩, hxs3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs3 with ⟨x4, xs4, ⟨hx4_pr, hx4p, hx4_le, _⟩, hxs4, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs4 with ⟨x5, xs5, ⟨hx5_pr, hx5p, hx5_le, _⟩, hxs5, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs5 with rfl
  have he2 : x2.2 = 1 := (hx2e rfl).symm
  have he3 : x3.2 = 2 := (hx3e rfl).symm
  rcases ys with _ | ⟨⟨p6, e6⟩, _ | ⟨⟨p7, e7⟩, _ | ⟨⟨p8, e8⟩, _ | _⟩⟩⟩
  · simp at hys_len
  · simp at hys_len
  · simp at hys_len
  · dsimp only [List.foldr] at hys_fold
    rcases hys_fold with ⟨hp6_lo, hp6_2, hp6, hp6_odd, he6, hp67, hp7_2, hp7, hp7_odd, he7, hp78, hp8_2, hp8, hp8_odd, he8, _⟩
    dsimp only at hx1_le hx4_le hx5_le
    by_cases hrec : 4 ≤ x1.2 ∧ 129 ≤ p6
    · have hxs' : List.Forall₂ (fun (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) =>
          x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
          [(3, 4, false), (7, 1, true), (17, 2, true), (19, 1, false), (31, 1, false)]
          [x1, x2, x3, x4, x5] := by
        refine List.Forall₂.cons ⟨hx1_pr, hx1p, hrec.1, fun h => by cases h⟩ ?_
        refine List.Forall₂.cons ⟨hx2_pr, hx2p, hx2_le, hx2e⟩ ?_
        refine List.Forall₂.cons ⟨hx3_pr, hx3p, hx3_le, hx3e⟩ ?_
        refine List.Forall₂.cons ⟨hx4_pr, hx4p, hx4_le, fun h => by cases h⟩ ?_
        refine List.Forall₂.cons ⟨hx5_pr, hx5p, hx5_le, fun h => by cases h⟩ List.Forall₂.nil
      exact h_cov [x1, x2, x3, x4, x5] [(p6, e6), (p7, e7), (p8, e8)]
        ⟨hxs', ⟨hrec.2, hp6_2, hp6, hp6_odd, he6, hp67, hp7_2, hp7, hp7_odd, he7, hp78, hp8_2, hp8, hp8_odd, he8, trivial⟩, hys_len⟩
        hpc hsize hweird hprim
    · have hcase : x1.2 = 3 ∨ (4 ≤ x1.2 ∧ p6 ≤ 128) := by omega
      have hn_eq : n = 3 ^ x1.2 * 7 * 17 ^ 2 * 19 ^ x4.2 * 31 ^ x5.2 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 := by
        dsimp only [n]
        simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
          List.prod_cons, List.prod_nil, mul_one, ← hx1p, ← hx2p, ← hx3p, ← hx4p, ← hx5p,
          he2, he3]
        ring
      exact hweird.2 (main_factored hsize hweird.1 hprim hx1_le hx4_le hx5_le hp6 hp7 hp8 hp6_lo hp67 hp78 hcase he6 he7 he8 hn_eq)
  · simp at hys_len

end OMA.OddWeirdBox3213_31_Conn

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1.H1 :=
  OMA.OddWeirdBox3213_31_Conn.main
