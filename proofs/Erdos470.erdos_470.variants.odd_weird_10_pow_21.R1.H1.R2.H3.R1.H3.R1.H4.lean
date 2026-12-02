import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic

/-!
# Proof of `Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R1.H4`

Every odd primitive abundant number `n < 10 ^ 21` with eight distinct prime factors
`[3, 13, r, s, t, p6, p7, p8]`, `2 ≤ v_3(n) ≤ 24`, `v_13(n) ≤ 10`, and `(r, s, t)` in
the seven allowed triples is pseudoperfect.

Outline:
1. Primitive abundance at `n / 3` with `2 ≤ v_3(n)` gives `6 * (sigma 1 n - 2 * n) < n`.
2. Pure abundancy inequalities bound `p6 < 61` and `p7 < 149`.
3. For each of the seven base products `m5 = 3^2 * 13 * r * s * t`, bitmask + greedy
   verification establishes subset-sum coverage `[51, S5 - 51]` of `m5.properDivisors`
   with `10 * (S5 - 51) ≥ 7 * m5`, together with small coprime residue-covering subsets
   `B_p` for `p ∈ {3, 13, r, s, t}`.
4. An overlapping-union lifting lemma propagates `[51, U]` multiplicatively through
   `3^(e3-2), 13^(e13-1), r^(er-1), s^(es-1), t^(et-1), p6^e6, p7^e7` to `w = n / p8^e8`,
   yielding coverage `[51, U_w]` with `10 * U_w ≥ 7 * w`.
5. For `w ≥ 10^14`, `p8 < 10^7` immediately satisfies the lifting step for `p8^e8`; for
   `w < 10^14`, a 5,437-leaf kernel `decide` check verifies `200 ≤ 2 * w - sigma 1 w`,
   forcing `100 * p8 < w`, which again satisfies the lifting step to `[51, U_n]` with
   `10 * U_n ≥ 7 * n > 6 * E`.
6. For `E < 51`, any divisibility of `sigma 1 w` by `13`, `9`/`17` (when `r = 17`),
   `27` (when `r = 19`), or `23` (when `23 ∈ {r, s, t}`) implies that the corresponding
   divisor divides `E`, and every positive multiple `< 51` is already represented in the
   9-element base subset. The remaining 7,584 modular-surviving prefixes `w` are ruled out
   by an O(1)-per-prefix unique-`p8` kernel `decide` certificate showing `51 ≤ E`.
-/

namespace OMA.OddWeird8H4

open Finset ArithmeticFunction

def LIMIT : ℕ := 10 ^ 21
def W_LIM : ℕ := 10 ^ 14
def C_COV : ℕ := 51

/- ## Section 1: Pure `ℕ` arithmetic, `powSum`, excess bounds, and unique-`q` bounds -/

def powSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => powSum p e * p + 1

lemma powSum_eq_sigma {p : ℕ} (hp : p.Prime) (e : ℕ) : powSum p e = sigma 1 (p ^ e) := by
  induction e with
  | zero => simp [powSum, isMultiplicative_sigma.map_one]
  | succ e ih =>
    rw [powSum, ih, sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp]
    rw [Finset.sum_range_succ' (fun k => p ^ k) (e + 1), pow_zero, Finset.sum_mul]
    simp_rw [pow_succ]

lemma powSum_pos (p e : ℕ) : 0 < powSum p e := by
  cases e with
  | zero => simp [powSum]
  | succ e => simp [powSum]

lemma powSum_mul_pred_add_one {p : ℕ} (hp : 1 ≤ p) (e : ℕ) :
    powSum p e * (p - 1) + 1 = p ^ (e + 1) := by
  induction e with
  | zero =>
    simp only [powSum, zero_add, pow_one, one_mul]
    omega
  | succ e ih =>
    rw [powSum, add_mul, one_mul, mul_right_comm, pow_succ]
    have h1 : powSum p e * (p - 1) * p + p = p ^ (e + 1) * p := by
      have := congrArg (· * p) ih
      linarith
    omega

lemma powSum_mul_pred_lt {p : ℕ} (hp : 1 < p) (e : ℕ) :
    powSum p e * (p - 1) < p ^ e * p := by
  have h := powSum_mul_pred_add_one (by omega : 1 ≤ p) e
  rw [pow_succ] at h
  omega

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

lemma powSum_three_ge_13 {e : ℕ} (he : 2 ≤ e) : 13 ≤ powSum 3 e := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 2 := ⟨e - 2, by omega⟩
  induction k with
  | zero => decide
  | succ k ih =>
    have : powSum 3 (k + 1 + 2) = powSum 3 (k + 2) * 3 + 1 := rfl
    omega

lemma sigma_mul_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    sigma 1 (a * b) = sigma 1 a * sigma 1 b :=
  isMultiplicative_sigma.map_mul_of_coprime h

lemma coprime_pow_of_lt {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q) :
    Nat.Coprime (p ^ a) (q ^ b) :=
  ((Nat.coprime_primes hp hq).mpr (Nat.ne_of_lt hlt)).pow a b

lemma coprime_pow_prime_of_lt {p q a : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q) :
    Nat.Coprime (p ^ a) q :=
  ((Nat.coprime_primes hp hq).mpr (Nat.ne_of_lt hlt)).pow_left a

lemma deficient_sigma_lt {m : ℕ} (hm : m.Deficient) : sigma 1 m < 2 * m := by
  unfold Nat.Deficient at hm
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

lemma pseudoperfect_of_excess_subset {n : ℕ} {t : Finset ℕ}
    (ha : n.Abundant) (ht : t ⊆ n.properDivisors)
    (hsum : ∑ d ∈ t, d = sigma 1 n - 2 * n) : n.Pseudoperfect := by
  have hsig : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp ha
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0; simp at hsig
  refine ⟨hn_pos, n.properDivisors \ t, Finset.sdiff_subset, ?_⟩
  have hdiff := Finset.sum_sdiff (f := fun d : ℕ => d) ht
  have htot := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  rw [sigma_one_apply] at hsum
  omega

lemma excess_lt_div6 {n e3 m : ℕ} (he3 : 2 ≤ e3) (hm : 0 < m)
    (hcop : Nat.Coprime 3 m) (hn : n = 3 ^ e3 * m)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient) :
    6 * (sigma 1 n - 2 * n) < n := by
  set d := 3 ^ (e3 - 1) * m
  have hd_mul : 3 * d = n := by
    dsimp [d]
    have h3 : 3 * 3 ^ (e3 - 1) = 3 ^ e3 := by
      rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega)]
    calc 3 * (3 ^ (e3 - 1) * m) = (3 * 3 ^ (e3 - 1)) * m := by ring
      _ = 3 ^ e3 * m := by rw [h3]
      _ = n := hn.symm
  have hd_pos : 0 < d := Nat.mul_pos (pow_pos (by omega) _) hm
  have hd_lt : d < n := by omega
  have hd_def : sigma 1 d < 2 * d :=
    deficient_sigma_lt (hprim d (Nat.mem_properDivisors.mpr ⟨⟨3, by rw [mul_comm]; exact hd_mul.symm⟩, hd_lt⟩))
  have hsig_d : sigma 1 d = powSum 3 (e3 - 1) * sigma 1 m := by
    dsimp [d]
    rw [sigma_mul_coprime (hcop.pow_left _), ← powSum_eq_sigma Nat.prime_three]
  have hsig_n : sigma 1 n = powSum 3 e3 * sigma 1 m := by
    rw [hn, sigma_mul_coprime (hcop.pow_left _), ← powSum_eq_sigma Nat.prime_three]
  have hps : powSum 3 e3 = powSum 3 (e3 - 1) * 3 + 1 := by
    obtain ⟨k, rfl⟩ : ∃ k, e3 = k + 1 := ⟨e3 - 1, by omega⟩
    rfl
  have hsig_eq : sigma 1 n = 3 * sigma 1 d + sigma 1 m := by
    rw [hsig_n, hsig_d, hps]; ring
  have hge13 : 13 * sigma 1 m ≤ sigma 1 n := by
    rw [hsig_n]
    exact Nat.mul_le_mul_right _ (powSum_three_ge_13 he3)
  have h3d_lt : 3 * sigma 1 d < 2 * n := by omega
  omega

lemma ratio_mono_le {a b : ℕ} (ha : 1 < a) (hab : a ≤ b) :
    b * (a - 1) ≤ (b - 1) * a := by
  have h1 : b * (a - 1) + b = b * a := by
    calc b * (a - 1) + b = b * (a - 1 + 1) := by ring
      _ = b * a := by rw [Nat.sub_add_cancel (by omega)]
  have h2 : (b - 1) * a + a = b * a := by
    calc (b - 1) * a + a = (b - 1 + 1) * a := by ring
      _ = b * a := by rw [Nat.sub_add_cancel (by omega)]
  omega

lemma powSum_ratio_le {p e a : ℕ} (hp : 1 < p) (ha : 1 < a) (hap : a ≤ p) :
    powSum p e * (a - 1) < p ^ e * a := by
  have h1 := powSum_mul_pred_lt hp e
  have h2 := ratio_mono_le ha hap
  have hmul : (powSum p e * (a - 1)) * (p - 1) < (p ^ e * a) * (p - 1) := by
    have ha1 := Nat.mul_lt_mul_of_pos_right h1 (by omega : 0 < a - 1)
    have ha2 : p ^ e * (p * (a - 1)) ≤ p ^ e * ((p - 1) * a) := Nat.mul_le_mul_left _ h2
    have he1 : powSum p e * (p - 1) * (a - 1) = (powSum p e * (a - 1)) * (p - 1) := by ring
    have he2 : p ^ e * p * (a - 1) = p ^ e * (p * (a - 1)) := by ring
    have he3 : p ^ e * ((p - 1) * a) = (p ^ e * a) * (p - 1) := by ring
    linarith only [ha1, ha2, he1, he2, he3]
  exact Nat.lt_of_mul_lt_mul_right hmul

lemma ab_tail1 {m sm p e a : ℕ} (hp : 1 < p) (ha : 1 < a) (hap : a ≤ p)
    (hab : 2 * (m * p ^ e) < sm * powSum p e) :
    2 * m * (a - 1) < sm * a := by
  have hsm_pos : 0 < sm := by
    by_contra h0
    have hsm0 : sm = 0 := by omega
    rw [hsm0, zero_mul] at hab
    omega
  have h1 := Nat.mul_lt_mul_of_pos_right hab (by omega : 0 < a - 1)
  have h2 := Nat.mul_lt_mul_of_pos_left (powSum_ratio_le (e := e) hp ha hap) hsm_pos
  have hmul : (2 * m * (a - 1)) * p ^ e < (sm * a) * p ^ e := by
    have he1 : 2 * (m * p ^ e) * (a - 1) = (2 * m * (a - 1)) * p ^ e := by ring
    have he2 : sm * powSum p e * (a - 1) = sm * (powSum p e * (a - 1)) := by ring
    have he3 : sm * (p ^ e * a) = (sm * a) * p ^ e := by ring
    linarith only [h1, h2, he1, he2, he3]
  exact Nat.lt_of_mul_lt_mul_right hmul

lemma ab_tail2 {m sm p1 e1 p2 e2 a1 a2 : ℕ}
    (hp1 : 1 < p1) (hp2 : 1 < p2) (ha1 : 1 < a1) (ha2 : 1 < a2)
    (h1 : a1 ≤ p1) (h2 : a2 ≤ p2)
    (hab : 2 * (m * p1 ^ e1 * p2 ^ e2) < sm * powSum p1 e1 * powSum p2 e2) :
    2 * m * (a1 - 1) * (a2 - 1) < sm * a1 * a2 := by
  have hstep1 := ab_tail1 (m := m * p1 ^ e1) (sm := sm * powSum p1 e1) hp2 ha2 h2 hab
  have hstep2 : 2 * (m * p1 ^ e1) * (a2 - 1) < sm * powSum p1 e1 * a2 := hstep1
  have hsm_pos : 0 < sm * a2 := by
    by_contra h0; have : sm * a2 = 0 := by omega
    have hsm0 : sm = 0 := by nlinarith
    rw [hsm0, zero_mul, zero_mul] at hab; omega
  have hr1 := powSum_ratio_le (e := e1) hp1 ha1 h1
  have hmul : (2 * m * (a1 - 1) * (a2 - 1)) * p1 ^ e1 < (sm * a1 * a2) * p1 ^ e1 := by
    have hm1 := Nat.mul_lt_mul_of_pos_right hstep2 (by omega : 0 < a1 - 1)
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
    rw [hsm0, zero_mul, zero_mul, zero_mul] at hab
    omega
  have hr1 := powSum_ratio_le (e := e1) hp1 ha1 h1
  have hmul : (2 * m * (a1 - 1) * (a2 - 1) * (a3 - 1)) * p1 ^ e1 < (sm * a1 * a2 * a3) * p1 ^ e1 := by
    have hm1 := Nat.mul_lt_mul_of_pos_right hstep1 (by omega : 0 < a1 - 1)
    have hm2 := Nat.mul_lt_mul_of_pos_left hr1 hsm_pos
    have he1 : 2 * (m * p1 ^ e1) * (a2 - 1) * (a3 - 1) * (a1 - 1) =
        (2 * m * (a1 - 1) * (a2 - 1) * (a3 - 1)) * p1 ^ e1 := by ring
    have he2 : sm * powSum p1 e1 * a2 * a3 * (a1 - 1) =
        (sm * a2 * a3) * (powSum p1 e1 * (a1 - 1)) := by ring
    have he3 : (sm * a2 * a3) * (p1 ^ e1 * a1) = (sm * a1 * a2 * a3) * p1 ^ e1 := by ring
    linarith only [hm1, hm2, he1, he2, he3]
  exact Nat.lt_of_mul_lt_mul_right hmul

lemma unique_q_bounds {w sw q eq : ℕ}
    (hq : q.Prime) (heq : 2 ≤ eq)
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

/- ## Section 2: Subset-sum coverage, residue-cover lifting, and 7 base specs -/

def Covered (D : Finset ℕ) (a b : ℕ) : Prop :=
  ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x

lemma covered_insert {D : Finset ℕ} {v a b : ℕ}
    (hv : v ∉ D) (hcover : Covered D a b) (hstep : a + v ≤ b + 1) :
    Covered (insert v D) a (b + v) := by
  intro x hlo hhi
  by_cases hxb : x ≤ b
  · obtain ⟨t, ht, hs⟩ := hcover x hlo hxb
    exact ⟨t, ht.trans (Finset.subset_insert v D), hs⟩
  · obtain ⟨t, ht, hs⟩ := hcover (x - v) (by omega) (by omega)
    have hvt : v ∉ t := fun hmem => hv (ht hmem)
    refine ⟨insert v t, Finset.insert_subset_insert v ht, ?_⟩
    rw [Finset.sum_insert hvt, hs]
    omega

lemma covered_lift_pow {D B : Finset ℕ} {m p C U MB : ℕ}
    (hp : p.Prime)
    (hD_dvd : ∀ d ∈ D, d ∣ m ∧ d < m)
    (hB_dvd : ∀ b ∈ B, b ∣ m ∧ b < m ∧ ¬ p ∣ b)
    (hcovD : Covered D C U)
    (hmodB : ∀ r < p, ∃ t ⊆ B, (∑ b ∈ t, b) ≤ MB ∧ (∑ b ∈ t, b) % p = r)
    (hstep : p * C + MB ≤ U + 1) :
    ∀ k : ℕ, ∃ E : Finset ℕ,
      (∀ d ∈ E, d ∣ m * p ^ k ∧ d < m * p ^ k) ∧
      Covered E C (p ^ k * U) := by
  intro k
  induction k with
  | zero =>
    exact ⟨D, by simpa using hD_dvd, by simpa using hcovD⟩
  | succ k ih =>
    obtain ⟨E, hE_dvd, hcovE⟩ := ih
    have hmul_inj : Function.Injective (p * ·) :=
      fun a b h => Nat.eq_of_mul_eq_mul_left hp.pos h
    refine ⟨E ∪ E.image (p * ·) ∪ B, ?_, ?_⟩
    · intro d hd
      rcases Finset.mem_union.mp hd with hd1 | hdB
      · rcases Finset.mem_union.mp hd1 with hdE | hdImg
        · obtain ⟨h1, h2⟩ := hE_dvd d hdE
          refine ⟨dvd_mul_of_dvd_left h1 p |> fun h => by rwa [mul_assoc, ← pow_succ] at h, ?_⟩
          have hp1 : 1 < p := hp.one_lt
          have hpos : 0 < m * p ^ k := Nat.pos_of_ne_zero (by
            intro h0; rw [h0] at h2; omega)
          calc d < m * p ^ k := h2
            _ = m * p ^ k * 1 := (mul_one _).symm
            _ < m * p ^ k * p := Nat.mul_lt_mul_of_pos_left hp1 hpos
            _ = m * p ^ (k + 1) := by rw [pow_succ]; ring
        · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hdImg
          obtain ⟨h1, h2⟩ := hE_dvd x hx
          refine ⟨?_, ?_⟩
          · rw [pow_succ, ← mul_assoc, mul_comm p x]
            exact mul_dvd_mul h1 dvd_rfl
          · calc p * x = x * p := mul_comm p x
              _ < (m * p ^ k) * p := Nat.mul_lt_mul_of_pos_right h2 hp.pos
              _ = m * p ^ (k + 1) := by rw [pow_succ]; ring
      · obtain ⟨h1, h2, _⟩ := hB_dvd d hdB
        refine ⟨dvd_mul_of_dvd_left h1 _, ?_⟩
        exact lt_of_lt_of_le h2 (Nat.le_mul_of_pos_right m (pow_pos hp.pos _))
    · intro x hxlo hxhi
      by_cases hle : x ≤ p ^ k * U
      · obtain ⟨t, ht, hsum⟩ := hcovE x hxlo hle
        exact ⟨t, ht.trans (Finset.subset_union_left.trans Finset.subset_union_left), hsum⟩
      · have hpk_ge1 : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
        have hU_le : U ≤ p ^ k * U := Nat.le_mul_of_pos_left U hpk_ge1
        have hx_ge : p * C + MB ≤ x := by omega
        obtain ⟨tB, htB, hs_le, hs_mod⟩ := hmodB (x % p) (Nat.mod_lt x hp.pos)
        set s := ∑ b ∈ tB, b
        have hdvd_p : p ∣ x - s := by
          apply Nat.dvd_of_mod_eq_zero
          have hsub : s ≤ x := by omega
          have hxm := Nat.div_add_mod x p
          have hsm := Nat.div_add_mod s p
          have heq : x - s = p * (x / p - s / p) := by
            have hdiv_le : s / p ≤ x / p := Nat.div_le_div_right hsub
            rw [Nat.mul_sub]
            omega
          rw [heq, Nat.mul_mod_right]
        set y := (x - s) / p
        have hpy : p * y = x - s := Nat.mul_div_cancel' hdvd_p
        have hy_lo : C ≤ y := by
          have : p * C ≤ p * y := by omega
          exact Nat.le_of_mul_le_mul_left this hp.pos
        have hy_hi : y ≤ p ^ k * U := by
          have : p * y ≤ p * (p ^ k * U) := by
            have hrew : p ^ (k + 1) * U = p * (p ^ k * U) := by rw [pow_succ]; ring
            omega
          exact Nat.le_of_mul_le_mul_left this hp.pos
        obtain ⟨tE, htE, hsumE⟩ := hcovE y hy_lo hy_hi
        have hdisj : Disjoint tB (tE.image (p * ·)) := by
          rw [Finset.disjoint_left]
          intro z hzB hzImg
          obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hzImg
          exact (hB_dvd _ (htB hzB)).2.2 (dvd_mul_right p u)
        refine ⟨tB ∪ tE.image (p * ·), ?_, ?_⟩
        · refine Finset.union_subset (htB.trans Finset.subset_union_right) ?_
          exact (Finset.image_subset_image htE).trans
            (Finset.subset_union_right.trans Finset.subset_union_left)
        · rw [Finset.sum_union hdisj, Finset.sum_image (fun a _ b _ h => hmul_inj h),
              ← Finset.mul_sum, hsumE]
          change s + p * y = x
          omega

lemma covered_lift_new_prime {D : Finset ℕ} {m p C U : ℕ}
    (hp : p.Prime) (hcop : Nat.Coprime m p) (hC : 1 ≤ C)
    (hD_dvd : ∀ d ∈ D, d ∣ m ∧ d < m)
    (hcovD : Covered D C U)
    (hstep : (p + 1) * (C + 1) ≤ U + 3) :
    ∀ k : ℕ, ∃ E : Finset ℕ,
      (∀ d ∈ E, d ∣ m * p ^ k ∧ d < m * p ^ k) ∧
      Covered E C (p ^ k * U) := by
  have hB_dvd : ∀ b ∈ D, b ∣ m ∧ b < m ∧ ¬ p ∣ b := by
    intro b hb
    obtain ⟨h1, h2⟩ := hD_dvd b hb
    refine ⟨h1, h2, fun hpb => ?_⟩
    have hpm : p ∣ m := hpb.trans h1
    have h1' : p ∣ Nat.gcd m p := Nat.dvd_gcd hpm dvd_rfl
    rw [hcop.gcd_eq_one] at h1'
    exact hp.not_dvd_one h1'
  have hmodD : ∀ r < p, ∃ t ⊆ D, (∑ b ∈ t, b) ≤ C + p - 1 ∧ (∑ b ∈ t, b) % p = r := by
    intro r hr
    set off := if C % p ≤ r then r - C % p else p + r - C % p
    set s := C + off
    have hs_lo : C ≤ s := by omega
    have hs_hi : s ≤ C + p - 1 := by
      have hmod_lt := Nat.mod_lt C hp.pos
      dsimp [s, off]; split_ifs <;> omega
    have hs_leU : s ≤ U := by
      have hp2 : 2 ≤ p := hp.two_le
      have hpc : 2 ≤ p * C := by nlinarith
      have hexp : (p + 1) * (C + 1) = p * C + C + p + 1 := by ring
      omega
    have hs_mod : s % p = r := by
      have hmod_lt := Nat.mod_lt C hp.pos
      have hdm := Nat.div_add_mod C p
      dsimp [s, off]
      split_ifs with hle
      · have heq : C + (r - C % p) = p * (C / p) + r := by omega
        rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
      · have heq : C + (p + r - C % p) = p * (C / p + 1) + r := by rw [mul_add, mul_one]; omega
        rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
    obtain ⟨t, ht, hsum⟩ := hcovD s hs_lo hs_leU
    exact ⟨t, ht, by omega, by rwa [hsum]⟩
  have hstep' : p * C + (C + p - 1) ≤ U + 1 := by
    have hp2 : 2 ≤ p := hp.two_le
    have : (p + 1) * (C + 1) = p * C + C + p + 1 := by ring
    omega
  exact covered_lift_pow hp hD_dvd hB_dvd hcovD hmodD hstep'

def isStrictSorted : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: t => decide (a < b) && isStrictSorted (b :: t)

lemma pairwise_lt_of_isStrictSorted : ∀ L : List ℕ, isStrictSorted L = true → L.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: t, h => by
    simp only [isStrictSorted, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := pairwise_lt_of_isStrictSorted (b :: t) h.2
    refine List.pairwise_cons.mpr ⟨?_, ih⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact h.1
    · exact lt_trans h.1 ((List.pairwise_cons.mp ih).1 x hxt)

lemma nodup_of_isStrictSorted {L : List ℕ} (h : isStrictSorted L = true) : L.Nodup :=
  (pairwise_lt_of_isStrictSorted L h).imp (fun hlt => Nat.ne_of_lt hlt)

def reachMask : List ℕ → ℕ
  | [] => 1
  | d :: ds => let m := reachMask ds; m ||| (m <<< d)

lemma subset_of_testBit_reachMask {L : List ℕ} (hnd : L.Nodup) :
    ∀ {x : ℕ}, (reachMask L).testBit x = true → ∃ t ⊆ L.toFinset, ∑ d ∈ t, d = x := by
  induction L with
  | nil =>
    intro x hx
    simp only [reachMask] at hx
    have hx0 : x = 0 := by
      cases x with
      | zero => rfl
      | succ k => simp [Nat.testBit_succ] at hx
    subst hx0
    exact ⟨∅, Finset.empty_subset _, by simp⟩
  | cons d ds ih =>
    obtain ⟨hd_not, hds_nd⟩ := List.nodup_cons.mp hnd
    intro x hx
    simp only [reachMask, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at hx
    rcases hx with h1 | ⟨hdx, h2⟩
    · obtain ⟨t, ht, hsum⟩ := ih hds_nd h1
      exact ⟨t, ht.trans (by simp), hsum⟩
    · obtain ⟨t, ht, hsum⟩ := ih hds_nd h2
      have hdt : d ∉ t := fun h => hd_not (List.mem_toFinset.mp (ht h))
      refine ⟨insert d t, ?_, ?_⟩
      · intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy
        · simp
        · exact List.mem_toFinset.mpr (List.mem_cons_of_mem d (List.mem_toFinset.mp (ht hy)))
      · rw [Finset.sum_insert hdt, hsum]
        omega

lemma testBit_of_allOnes_mask {mask C len i : ℕ}
    (h : ((mask >>> C) &&& ((1 <<< len) - 1)) = (1 <<< len) - 1) (hi : i < len) :
    mask.testBit (C + i) = true := by
  have htb := congrArg (fun z => z.testBit i) h
  have hpow : (1 <<< len : ℕ) = 2 ^ len := by simp [Nat.shiftLeft_eq]
  rw [hpow, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one] at htb
  simpa [hi] using htb

def checkStepList (C U : ℕ) : List ℕ → Bool
  | [] => true
  | d :: ds => decide (C + d ≤ U + 1) && checkStepList C (U + d) ds

lemma covered_of_checkStepList {C : ℕ} :
    ∀ (rest : List ℕ) (D : Finset ℕ) (U : ℕ),
      rest.Nodup → (∀ d ∈ rest, d ∉ D) →
      Covered D C U → checkStepList C U rest = true →
      Covered (D ∪ rest.toFinset) C (U + rest.sum) := by
  intro rest
  induction rest with
  | nil =>
    intro D U _ _ hcov _
    simpa using hcov
  | cons d ds ih =>
    intro D U hnd hdisj hcov hchk
    obtain ⟨hd_not, hds_nd⟩ := List.nodup_cons.mp hnd
    simp only [checkStepList, Bool.and_eq_true, decide_eq_true_eq] at hchk
    have hdD : d ∉ D := hdisj d (by simp)
    have hcov1 : Covered (insert d D) C (U + d) := covered_insert hdD hcov hchk.1
    have hdisj1 : ∀ x ∈ ds, x ∉ insert d D := by
      intro x hx hmem
      rcases Finset.mem_insert.mp hmem with rfl | hD
      · exact hd_not hx
      · exact hdisj x (List.mem_cons_of_mem d hx) hD
    have hres := ih (insert d D) (U + d) hds_nd hdisj1 hcov1 hchk.2
    have hset : insert d D ∪ ds.toFinset = D ∪ (d :: ds).toFinset := by
      ext x; simp
    rw [hset] at hres
    simpa [List.sum_cons, add_assoc] using hres

def checkCovSpec (C m : ℕ) (base rest : List ℕ) : Bool :=
  let all := base ++ rest
  let S0 := base.sum
  let U := S0 + rest.sum - C
  let len := S0 + 1 - 2 * C
  let allOnes := (1 <<< len) - 1
  isStrictSorted all &&
  all.all (fun d => decide (d ∣ m ∧ d < m)) &&
  decide (2 * C ≤ S0) &&
  decide (((reachMask base >>> C) &&& allOnes) = allOnes) &&
  checkStepList C (S0 - C) rest &&
  decide (700000 ≤ U) &&
  decide (7 * m ≤ 10 * U)

lemma checkCovSpec_sound {C m : ℕ} {base rest : List ℕ}
    (h : checkCovSpec C m base rest = true) :
    ∃ D : Finset ℕ, ∃ U : ℕ,
      (∀ d ∈ D, d ∣ m ∧ d < m) ∧
      700000 ≤ U ∧
      7 * m ≤ 10 * U ∧
      Covered D C U ∧
      base.Nodup ∧
      (∀ d ∈ base, d ∣ m ∧ d < m) := by
  simp only [checkCovSpec, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hsort, hall⟩, h2C⟩, hmask⟩, hstep⟩, hU700⟩, hU7m⟩ := h
  have hnd : (base ++ rest).Nodup := nodup_of_isStrictSorted hsort
  have hbase_nd : base.Nodup := (List.nodup_append.mp hnd).1
  have hrest_nd : rest.Nodup := (List.nodup_append.mp hnd).2.1
  have hdisj : ∀ d ∈ rest, d ∉ base.toFinset := by
    intro d hd hmem
    exact (List.nodup_append.mp hnd).2.2 d (List.mem_toFinset.mp hmem) d hd rfl
  have hcov0 : Covered base.toFinset C (base.sum - C) := by
    intro x hlo hhi
    have hbit := testBit_of_allOnes_mask hmask (i := x - C) (by omega)
    have hadd : C + (x - C) = x := by omega
    rw [hadd] at hbit
    exact subset_of_testBit_reachMask hbase_nd hbit
  have hcov1 := covered_of_checkStepList rest base.toFinset (base.sum - C) hrest_nd hdisj hcov0 hstep
  have hunion : base.toFinset ∪ rest.toFinset = (base ++ rest).toFinset := by
    ext x; simp
  rw [hunion] at hcov1
  refine ⟨(base ++ rest).toFinset, base.sum + rest.sum - C, ?_, hU700, hU7m, ?_, hbase_nd, ?_⟩
  · intro d hd; exact hall d (List.mem_toFinset.mp hd)
  · have heq : base.sum - C + rest.sum = base.sum + rest.sum - C := by omega
    rwa [heq] at hcov1
  · intro d hd; exact hall d (List.mem_append_left rest hd)

def checkModCover (p MB m : ℕ) (B : List ℕ) : Bool :=
  let mask := reachMask B
  isStrictSorted B &&
  B.all (fun d => decide (d ∣ m ∧ d < m ∧ ¬ p ∣ d)) &&
  (List.range p).all (fun r =>
    (List.range (MB + 1)).any (fun s => decide (s % p == r) && mask.testBit s))

lemma checkModCover_sound {p MB m : ℕ} {B : List ℕ} (h : checkModCover p MB m B = true) :
    ∃ BF : Finset ℕ,
      (∀ b ∈ BF, b ∣ m ∧ b < m ∧ ¬ p ∣ b) ∧
      (∀ r < p, ∃ t ⊆ BF, (∑ b ∈ t, b) ≤ MB ∧ (∑ b ∈ t, b) % p = r) := by
  simp only [checkModCover, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    decide_eq_true_eq, beq_iff_eq, List.mem_range] at h
  obtain ⟨⟨hsort, hall⟩, hmods⟩ := h
  have hnd : B.Nodup := nodup_of_isStrictSorted hsort
  refine ⟨B.toFinset, fun b hb => hall b (List.mem_toFinset.mp hb), ?_⟩
  intro r hr
  obtain ⟨s, hs_lt, hs_mod, hs_bit⟩ := hmods r hr
  obtain ⟨t, ht, hsum⟩ := subset_of_testBit_reachMask hnd hs_bit
  exact ⟨t, ht, by omega, by rwa [hsum]⟩

def checkSmallMults (g C : ℕ) (base : List ℕ) : Bool :=
  let mask := reachMask base
  (List.range C).all (fun x => decide (x = 0 ∨ x % g ≠ 0) || mask.testBit x)

lemma checkSmallMults_sound {g C : ℕ} {base : List ℕ} (hnd : base.Nodup)
    (h : checkSmallMults g C base = true)
    {E : ℕ} (hEpos : 0 < E) (hElt : E < C) (hdvd : g ∣ E) :
    ∃ t ⊆ base.toFinset, ∑ d ∈ t, d = E := by
  simp only [checkSmallMults, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.mem_range] at h
  have hmod0 : E % g = 0 := Nat.mod_eq_zero_of_dvd hdvd
  have hbit : (reachMask base).testBit E = true := by
    rcases h E hElt with hskip | hbit
    · omega
    · exact hbit
  exact subset_of_testBit_reachMask hnd hbit

def checkTripleCov (r s t : ℕ) (base rest b3 b13 br bs bt : List ℕ) : Bool :=
  let m5 := 9 * 13 * r * s * t
  checkCovSpec C_COV m5 base rest &&
  checkModCover 3 14 m5 b3 &&
  checkModCover 13 60 m5 b13 &&
  checkModCover r 55 m5 br &&
  checkModCover s 65 m5 bs &&
  checkModCover t 80 m5 bt &&
  checkSmallMults 13 C_COV base &&
  (if r == 17 then checkSmallMults 9 C_COV base && checkSmallMults 17 C_COV base
   else checkSmallMults 27 C_COV base) &&
  (if s == 23 || t == 23 then checkSmallMults 23 C_COV base else true)

def b3_all : List ℕ := [1, 13]

def base_17_19_23 : List ℕ := [1, 3, 9, 13, 17, 19, 23, 39, 51]
def rest_17_19_23 : List ℕ :=
  [57, 69, 117, 153, 171, 207, 221, 247, 299, 323, 391, 437, 663, 741, 897, 969, 1173, 1311,
   1989, 2223, 2691, 2907, 3519, 3933, 4199, 5083, 5681, 7429, 12597, 15249, 17043, 22287,
   37791, 45747, 51129, 66861, 96577, 289731]

def base_17_19_29 : List ℕ := [1, 3, 9, 13, 17, 19, 29, 39, 51]
def rest_17_19_29 : List ℕ :=
  [57, 87, 117, 153, 171, 221, 247, 261, 323, 377, 493, 551, 663, 741, 969, 1131, 1479, 1653,
   1989, 2223, 2907, 3393, 4199, 4437, 4959, 6409, 7163, 9367, 12597, 19227, 21489, 28101,
   37791, 57681, 64467, 84303, 121771, 365313]

def base_17_19_31 : List ℕ := [1, 3, 9, 13, 17, 19, 31, 39, 51]
def rest_17_19_31 : List ℕ :=
  [57, 93, 117, 153, 171, 221, 247, 279, 323, 403, 527, 589, 663, 741, 969, 1209, 1581, 1767,
   1989, 2223, 2907, 3627, 4199, 4743, 5301, 6851, 7657, 10013, 12597, 20553, 22971, 30039,
   37791, 61659, 68913, 90117, 130169, 390507]

def base_17_19_37 : List ℕ := [1, 3, 9, 13, 17, 19, 37, 39, 51]
def rest_17_19_37 : List ℕ :=
  [57, 111, 117, 153, 171, 221, 247, 323, 333, 481, 629, 663, 703, 741, 969, 1443, 1887, 1989,
   2109, 2223, 2907, 4199, 4329, 5661, 6327, 8177, 9139, 11951, 12597, 24531, 27417, 35853,
   37791, 73593, 82251, 107559, 155363, 466089]

def base_17_23_29 : List ℕ := [1, 3, 9, 13, 17, 23, 29, 39, 51]
def rest_17_23_29 : List ℕ :=
  [69, 87, 117, 153, 207, 221, 261, 299, 377, 391, 493, 663, 667, 897, 1131, 1173, 1479, 1989,
   2001, 2691, 3393, 3519, 4437, 5083, 6003, 6409, 8671, 11339, 15249, 19227, 26013, 34017,
   45747, 57681, 78039, 102051, 147407, 442221]

def base_17_23_31 : List ℕ := [1, 3, 9, 13, 17, 23, 31, 39, 51]
def rest_17_23_31 : List ℕ :=
  [69, 93, 117, 153, 207, 221, 279, 299, 391, 403, 527, 663, 713, 897, 1173, 1209, 1581, 1989,
   2139, 2691, 3519, 3627, 4743, 5083, 6417, 6851, 9269, 12121, 15249, 20553, 27807, 36363,
   45747, 61659, 83421, 109089, 157573, 472719]

def base_19_23_29 : List ℕ := [1, 3, 9, 13, 19, 23, 29, 39, 57]
def rest_19_23_29 : List ℕ :=
  [69, 87, 117, 171, 207, 247, 261, 299, 377, 437, 551, 667, 741, 897, 1131, 1311, 1653, 2001,
   2223, 2691, 3393, 3933, 4959, 5681, 6003, 7163, 8671, 12673, 17043, 21489, 26013, 38019,
   51129, 64467, 78039, 114057, 164749, 494247]

lemma ok_cov_1 : checkTripleCov 17 19 23 base_17_19_23 rest_17_19_23
    b3_all [1, 3, 9, 17, 19] [1, 3, 9, 13, 19] [1, 3, 9, 13, 17] [1, 3, 9, 13, 17, 19] = true := by decide

lemma ok_cov_2 : checkTripleCov 17 19 29 base_17_19_29 rest_17_19_29
    b3_all [1, 3, 9, 17, 19] [1, 3, 9, 13, 19] [1, 3, 9, 13, 17] [1, 3, 9, 13, 17, 19] = true := by decide

lemma ok_cov_3 : checkTripleCov 17 19 31 base_17_19_31 rest_17_19_31
    b3_all [1, 3, 9, 17, 19] [1, 3, 9, 13, 19] [1, 3, 9, 13, 17] [1, 3, 9, 13, 17, 19, 39] = true := by decide

lemma ok_cov_4 : checkTripleCov 17 19 37 base_17_19_37 rest_17_19_37
    b3_all [1, 3, 9, 17, 19] [1, 3, 9, 13, 19] [1, 3, 9, 13, 17] [1, 3, 9, 13, 17, 19] = true := by decide

lemma ok_cov_5 : checkTripleCov 17 23 29 base_17_23_29 rest_17_23_29
    b3_all [1, 3, 9, 17, 23] [1, 3, 9, 13, 23] [1, 3, 9, 13, 17, 29] [1, 3, 9, 13, 17, 23] = true := by decide

lemma ok_cov_6 : checkTripleCov 17 23 31 base_17_23_31 rest_17_23_31
    b3_all [1, 3, 9, 17, 23] [1, 3, 9, 13, 23] [1, 3, 9, 13, 17, 31] [1, 3, 9, 13, 17, 23, 39] = true := by decide

lemma ok_cov_7 : checkTripleCov 19 23 29 base_19_23_29 rest_19_23_29
    b3_all [1, 3, 9, 19, 23, 29] [1, 3, 9, 13, 23, 29] [1, 3, 9, 13, 19, 29] [1, 3, 9, 13, 19, 23, 39] = true := by decide

/- ## Section 3: Prime list `PRIMES` (odd primes in `[29, 149]`) and `PrimeCover` -/

def PRIMES : List ℕ :=
  [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
   101, 103, 107, 109, 113, 127, 131, 137, 139, 149]

def tailAfter (t : ℕ) : List ℕ := PRIMES.filter (fun p => decide (t < p))

def hasSmallDiv (x : ℕ) : Bool :=
  ([3, 5, 7, 11] : List ℕ).any (fun d => decide (d < x) && decide (x % d == 0))

lemma not_prime_of_hasSmallDiv {x : ℕ} (h : hasSmallDiv x = true) : ¬ x.Prime := by
  intro hx
  simp only [hasSmallDiv, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq] at h
  obtain ⟨d, hd_mem, hd_lt, hd_mod⟩ := h
  have hd_dvd : d ∣ x := Nat.dvd_of_mod_eq_zero hd_mod
  have hd_ge3 : 3 ≤ d := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd_mem
    rcases hd_mem with rfl | rfl | rfl | rfl <;> omega
  rcases hx.eq_one_or_self_of_dvd d hd_dvd with rfl | rfl <;> omega

def checkOddWalk : ℕ → ℕ → List ℕ → Bool
  | 0, _, ps => ps.isEmpty
  | fuel + 1, x, ps =>
    match ps with
    | p :: rest =>
      if x == p then checkOddWalk fuel (x + 2) rest
      else if x < p then hasSmallDiv x && checkOddWalk fuel (x + 2) ps
      else false
    | [] => hasSmallDiv x && checkOddWalk fuel (x + 2) []

lemma checkOddWalk_sound :
    ∀ (fuel x : ℕ) (ps : List ℕ),
      x % 2 = 1 → checkOddWalk fuel x ps = true →
      ∀ q : ℕ, q.Prime → q % 2 = 1 → x ≤ q → q < x + 2 * fuel → q ∈ ps
  | 0, x, _, _, _, q, _, _, hlo, hhi => by omega
  | fuel + 1, x, ps, hxodd, hchk, q, hq, hqodd, hlo, hhi => by
    cases ps with
    | nil =>
      simp only [checkOddWalk, Bool.and_eq_true] at hchk
      by_cases hqx : q = x
      · subst hqx; exact absurd hq (not_prime_of_hasSmallDiv hchk.1)
      · exact checkOddWalk_sound fuel (x + 2) [] (by omega) hchk.2 q hq hqodd (by omega) (by omega)
    | cons p rest =>
      simp only [checkOddWalk] at hchk
      by_cases hxp : x = p
      · simp only [hxp, beq_self_eq_true, ↓reduceIte] at hchk
        by_cases hqp : q = p
        · subst hqp; exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem p
            (checkOddWalk_sound fuel (p + 2) rest (by omega) hchk q hq hqodd (by omega) (by omega))
      · have hbeq : (x == p) = false := beq_false_of_ne hxp
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hchk
        by_cases hlt : x < p
        · simp only [hlt, ↓reduceIte, Bool.and_eq_true] at hchk
          by_cases hqx : q = x
          · subst hqx; exact absurd hq (not_prime_of_hasSmallDiv hchk.1)
          · exact checkOddWalk_sound fuel (x + 2) (p :: rest) (by omega) hchk.2 q hq hqodd
              (by omega) (by omega)
        · simp only [hlt, ↓reduceIte] at hchk
          exact absurd hchk Bool.false_ne_true

lemma ok_primes_sorted : isStrictSorted PRIMES = true := by decide
lemma ok_primes_bounds : PRIMES.all (fun p => decide (29 ≤ p ∧ p ≤ 149)) = true := by decide
lemma ok_primes_walk : checkOddWalk 61 29 PRIMES = true := by decide

def PrimeCover (lo hi : ℕ) (ps : List ℕ) : Prop :=
  ps.Pairwise (· < ·) ∧
  (∀ p ∈ ps, lo ≤ p ∧ p ≤ hi) ∧
  (∀ q : ℕ, q.Prime → lo ≤ q → q ≤ hi → q ∈ ps)

lemma primeCover_PRIMES : PrimeCover 29 149 PRIMES := by
  refine ⟨pairwise_lt_of_isStrictSorted PRIMES ok_primes_sorted, ?_, ?_⟩
  · intro p hp
    have h := List.all_eq_true.mp ok_primes_bounds p hp
    simpa only [decide_eq_true_eq] using h
  · intro q hq hq29 hq149
    have hqodd : q % 2 = 1 := by
      rcases hq.eq_two_or_odd with rfl | hodd
      · omega
      · exact hodd
    exact checkOddWalk_sound 61 29 PRIMES (by omega) ok_primes_walk q hq hqodd hq29 (by omega)

lemma primeCover_tail {lo hi p : ℕ} {rest : List ℕ} (hc : PrimeCover lo hi (p :: rest)) :
    PrimeCover (p + 1) hi rest := by
  have hpw := List.pairwise_cons.mp hc.1
  refine ⟨hpw.2, ?_, ?_⟩
  · intro x hx
    exact ⟨by have := hpw.1 x hx; omega, (hc.2.1 x (List.mem_cons_of_mem p hx)).2⟩
  · intro q hq hqlo hqhi
    have hmem := hc.2.2 q hq (by have := (hc.2.1 p (List.mem_cons_self ..)).1; omega) hqhi
    rcases List.mem_cons.mp hmem with rfl | hrest
    · omega
    · exact hrest

lemma primeCover_tailAfter {t : ℕ} (ht : 23 ≤ t) : PrimeCover (max 29 (t + 1)) 149 (tailAfter t) := by
  refine ⟨primeCover_PRIMES.1.filter _, ?_, ?_⟩
  · intro p hp
    obtain ⟨hpP, hlt⟩ := List.mem_filter.mp hp
    simp only [decide_eq_true_eq] at hlt
    have hb := primeCover_PRIMES.2.1 p hpP
    omega
  · intro q hq hqlo hqhi
    refine List.mem_filter.mpr ⟨primeCover_PRIMES.2.2 q hq (by omega) hqhi, ?_⟩
    simp only [decide_eq_true_eq]; omega

lemma primeCover_head_le {lo hi p q : ℕ} {rest : List ℕ}
    (hc : PrimeCover lo hi (p :: rest)) (hq : q.Prime) (hqlo : lo ≤ q) : p ≤ q := by
  by_cases hle : q ≤ hi
  · have hmem := hc.2.2 q hq hqlo hle
    rcases List.mem_cons.mp hmem with rfl | hrest
    · exact le_rfl
    · exact ((List.pairwise_cons.mp hc.1).1 q hrest).le
  · have hp_hi := (hc.2.1 p (List.mem_cons_self ..)).2
    omega

/- ## Section 4: Computable kernel verifiers and their soundness -/

def modKill (r s t sw : ℕ) : Bool :=
  (sw % 13 == 0) ||
  (decide (r == 17) && ((sw % 9 == 0) || (sw % 17 == 0))) ||
  (decide (r == 19) && (sw % 27 == 0)) ||
  ((decide (s == 23) || decide (t == 23)) && (sw % 23 == 0))

lemma modKill_mul_right {r s t a b : ℕ} (h : modKill r s t a = true) :
    modKill r s t (a * b) = true := by
  simp only [modKill, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h ⊢
  rcases h with (((h13 | ⟨hr17, h9 | h17⟩) | ⟨hr19, h27⟩) | ⟨hst, h23⟩)
  · left; left; left; exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h13) b)
  · left; left; right; exact ⟨hr17, Or.inl (Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h9) b))⟩
  · left; left; right; exact ⟨hr17, Or.inr (Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h17) b))⟩
  · left; right; exact ⟨hr19, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h27) b)⟩
  · right; exact ⟨hst, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h23) b)⟩

def checkPowE8 (w sw q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, qe, psq =>
    if w * qe ≥ LIMIT then true
    else if sw * psq > 2 * w * qe then decide (sw * psq - 2 * w * qe ≥ C_COV)
    else checkPowE8 w sw q fuel (qe * q) (psq * q + 1)

def checkLeafSmallE (r s t w sw p7 : ℕ) : Bool :=
  if w * (p7 + 2) ≥ LIMIT then true
  else if sw ≥ 2 * w then true
  else if modKill r s t sw then true
  else
    let D := 2 * w - sw
    if D * (p7 + 2) ≥ 2 * w then true
    else if D < C_COV then false
    else
      let p8_1 := (sw - 1) / D
      let ok1 := decide (p8_1 ≤ p7) || decide (w * p8_1 ≥ LIMIT) || decide (sw - D * p8_1 ≥ C_COV)
      let p8_2 := (2 * w) / D
      let ok2 := decide ((2 * w) % D == 0) || decide (p8_2 ≤ p7) ||
        decide (w * p8_2 * p8_2 ≥ LIMIT) ||
        checkPowE8 w sw p8_2 40 (p8_2 * p8_2) (p8_2 * p8_2 + p8_2 + 1)
      ok1 && ok2

def loopE7SmallE (r s t n6 s6 p7 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe, sp =>
    let w := n6 * pe
    if w * (p7 + 2) ≥ LIMIT then true
    else
      let sw := s6 * sp
      if sw ≥ 2 * w then true
      else checkLeafSmallE r s t w sw p7 && loopE7SmallE r s t n6 s6 p7 fuel (pe * p7) (sp * p7 + 1)

def loopP7SmallE (r s t n6 s6 : ℕ) : List ℕ → Bool
  | [] => false
  | p7 :: rest =>
    if n6 * p7 * (p7 + 2) ≥ LIMIT then true
    else if s6 * p7 * (p7 + 2) ≤ 2 * n6 * (p7 - 1) * (p7 + 1) then true
    else loopE7SmallE r s t n6 s6 p7 40 p7 (p7 + 1) && loopP7SmallE r s t n6 s6 rest

def loopE6SmallE (r s t nt st p6 : ℕ) (rest : List ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe, sp =>
    let n6 := nt * pe
    if n6 * (p6 + 2) * (p6 + 4) ≥ LIMIT then true
    else
      let s6 := st * sp
      if s6 ≥ 2 * n6 then true
      else
        (if modKill r s t s6 then true else loopP7SmallE r s t n6 s6 rest) &&
        loopE6SmallE r s t nt st p6 rest fuel (pe * p6) (sp * p6 + 1)

def loopP6SmallE (r s t nt st : ℕ) : List ℕ → Bool
  | [] => false
  | p6 :: rest =>
    if nt * p6 * (p6 + 2) * (p6 + 4) ≥ LIMIT then true
    else if st * p6 * (p6 + 2) * (p6 + 4) ≤ 2 * nt * (p6 - 1) * (p6 + 1) * (p6 + 3) then true
    else loopE6SmallE r s t nt st p6 rest 40 p6 (p6 + 1) && loopP6SmallE r s t nt st rest

def loopEtSmallE (r s t ns ss : ℕ) (ps : List ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe, sp =>
    let nt := ns * pe
    if nt * (t + 2) * (t + 4) * (t + 6) ≥ LIMIT then true
    else
      let st := ss * sp
      if st ≥ 2 * nt then true
      else
        (if modKill r s t st then true else loopP6SmallE r s t nt st ps) &&
        loopEtSmallE r s t ns ss ps fuel (pe * t) (sp * t + 1)

def loopEsSmallE (r s t nr sr : ℕ) (ps : List ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe, sp =>
    let ns := nr * pe
    if ns * t * (t + 2) * (t + 4) * (t + 6) ≥ LIMIT then true
    else
      let ss := sr * sp
      if ss ≥ 2 * ns then true
      else
        (if modKill r s t ss then true else loopEtSmallE r s t ns ss ps 40 t (t + 1)) &&
        loopEsSmallE r s t nr sr ps fuel (pe * s) (sp * s + 1)

def loopErSmallE (r s t n13 s13 : ℕ) (ps : List ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe, sp =>
    let nr := n13 * pe
    if nr * s * t * (t + 2) * (t + 4) * (t + 6) ≥ LIMIT then true
    else
      let sr := s13 * sp
      if sr ≥ 2 * nr then true
      else
        (if modKill r s t sr then true else loopEsSmallE r s t nr sr ps 40 s (s + 1)) &&
        loopErSmallE r s t n13 s13 ps fuel (pe * r) (sp * r + 1)

def loopE13SmallE (r s t e3 n3 s3 : ℕ) (ps : List ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | fuel + 1, e13, pe, sp =>
    let n13 := n3 * pe
    if n13 * r * s * t * (t + 2) * (t + 4) * (t + 6) ≥ LIMIT then true
    else
      let s13 := s3 * sp
      if s13 ≥ 2 * n13 then true
      else
        let skip := (e3 == 2 || (e3 == 3 && e13 == 1)) && decide (s != 19)
        (if skip || modKill r s t s13 then true else loopErSmallE r s t n13 s13 ps 40 r (r + 1)) &&
        loopE13SmallE r s t e3 n3 s3 ps fuel (e13 + 1) (pe * 13) (sp * 13 + 1)

def loopE3SmallE (r s t : ℕ) (ps : List ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | fuel + 1, e3, pe, sp =>
    if pe * 13 * r * s * t * (t + 2) * (t + 4) * (t + 6) ≥ LIMIT then true
    else
      (if modKill r s t sp then true else loopE13SmallE r s t e3 pe sp ps 10 1 13 14) &&
      loopE3SmallE r s t ps fuel (e3 + 1) (pe * 3) (sp * 3 + 1)

def checkTripleSmallE (r s t : ℕ) : Bool :=
  if r == 19 then loopE3SmallE r s t (tailAfter t) 21 4 81 121
  else loopE3SmallE r s t (tailAfter t) 23 2 9 13

-- Check Dw >= 200 for ALL w < 10^14 (no modular kill)
def loopE7Dw (n6 s6 p7 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe, sp =>
    let w := n6 * pe
    if w ≥ W_LIM then true
    else
      let sw := s6 * sp
      if sw ≥ 2 * w then true
      else decide (2 * w - sw ≥ 200) && loopE7Dw n6 s6 p7 fuel (pe * p7) (sp * p7 + 1)

def loopP7Dw (n6 s6 : ℕ) : List ℕ → Bool
  | [] => false
  | p7 :: rest =>
    if n6 * p7 ≥ W_LIM then true
    else if s6 * p7 * (p7 + 2) ≤ 2 * n6 * (p7 - 1) * (p7 + 1) then true
    else loopE7Dw n6 s6 p7 30 p7 (p7 + 1) && loopP7Dw n6 s6 rest

def loopE6Dw (nt st p6 : ℕ) (rest : List ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe, sp =>
    let n6 := nt * pe
    if n6 * (p6 + 2) ≥ W_LIM then true
    else
      let s6 := st * sp
      if s6 ≥ 2 * n6 then true
      else loopP7Dw n6 s6 rest && loopE6Dw nt st p6 rest fuel (pe * p6) (sp * p6 + 1)

def loopP6Dw (nt st : ℕ) : List ℕ → Bool
  | [] => false
  | p6 :: rest =>
    if nt * p6 * (p6 + 2) ≥ W_LIM then true
    else if st * p6 * (p6 + 2) * (p6 + 4) ≤ 2 * nt * (p6 - 1) * (p6 + 1) * (p6 + 3) then true
    else loopE6Dw nt st p6 rest 30 p6 (p6 + 1) && loopP6Dw nt st rest

def loopEtDw (t ns ss : ℕ) (ps : List ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe, sp =>
    let nt := ns * pe
    if nt * (t + 2) * (t + 4) ≥ W_LIM then true
    else
      let st := ss * sp
      if st ≥ 2 * nt then true
      else loopP6Dw nt st ps && loopEtDw t ns ss ps fuel (pe * t) (sp * t + 1)

def loopEsDw (s t nr sr : ℕ) (ps : List ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe, sp =>
    let ns := nr * pe
    if ns * t * (t + 2) * (t + 4) ≥ W_LIM then true
    else
      let ss := sr * sp
      if ss ≥ 2 * ns then true
      else loopEtDw t ns ss ps 30 t (t + 1) && loopEsDw s t nr sr ps fuel (pe * s) (sp * s + 1)

def loopErDw (r s t n13 s13 : ℕ) (ps : List ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe, sp =>
    let nr := n13 * pe
    if nr * s * t * (t + 2) * (t + 4) ≥ W_LIM then true
    else
      let sr := s13 * sp
      if sr ≥ 2 * nr then true
      else loopEsDw s t nr sr ps 30 s (s + 1) && loopErDw r s t n13 s13 ps fuel (pe * r) (sp * r + 1)

def loopE13Dw (r s t e3 n3 s3 : ℕ) (ps : List ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | fuel + 1, e13, pe, sp =>
    let n13 := n3 * pe
    if n13 * r * s * t * (t + 2) * (t + 4) ≥ W_LIM then true
    else
      let s13 := s3 * sp
      if s13 ≥ 2 * n13 then true
      else
        let skip := (e3 == 2 || (e3 == 3 && e13 == 1)) && decide (s != 19)
        (if skip then true else loopErDw r s t n13 s13 ps 30 r (r + 1)) &&
        loopE13Dw r s t e3 n3 s3 ps fuel (e13 + 1) (pe * 13) (sp * 13 + 1)

def loopE3Dw (r s t : ℕ) (ps : List ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | fuel + 1, e3, pe, sp =>
    if pe * 13 * r * s * t * (t + 2) * (t + 4) ≥ W_LIM then true
    else loopE13Dw r s t e3 pe sp ps 10 1 13 14 && loopE3Dw r s t ps fuel (e3 + 1) (pe * 3) (sp * 3 + 1)

def checkTripleDw (r s t : ℕ) : Bool :=
  if r == 19 then loopE3Dw r s t (tailAfter t) 21 4 81 121
  else loopE3Dw r s t (tailAfter t) 23 2 9 13

lemma ok_se_1 : checkTripleSmallE 17 19 23 = true := by decide
lemma ok_se_2 : checkTripleSmallE 17 19 29 = true := by decide
lemma ok_se_3 : checkTripleSmallE 17 19 31 = true := by decide
lemma ok_se_4 : checkTripleSmallE 17 19 37 = true := by decide
lemma ok_se_5 : checkTripleSmallE 17 23 29 = true := by decide
lemma ok_se_6 : checkTripleSmallE 17 23 31 = true := by decide
lemma ok_se_7 : checkTripleSmallE 19 23 29 = true := by decide

lemma ok_dw_1 : checkTripleDw 17 19 23 = true := by decide
lemma ok_dw_2 : checkTripleDw 17 19 29 = true := by decide
lemma ok_dw_3 : checkTripleDw 17 19 31 = true := by decide
lemma ok_dw_4 : checkTripleDw 17 19 37 = true := by decide
lemma ok_dw_5 : checkTripleDw 17 23 29 = true := by decide
lemma ok_dw_6 : checkTripleDw 17 23 31 = true := by decide
lemma ok_dw_7 : checkTripleDw 19 23 29 = true := by decide

/- ### Soundness of `checkTripleSmallE` and `checkTripleDw` -/

lemma checkPowE8_sound {w sw q eq : ℕ}
    (hq : q.Prime) (hw : 0 < w)
    (hcop : Nat.Coprime w q)
    (hsize : w * q ^ eq < LIMIT)
    (hab : 2 * (w * q ^ eq) < sw * powSum q eq)
    (hsig_w : sigma 1 w = sw)
    (hprim : ∀ d ∈ (w * q ^ eq).properDivisors, d.Deficient) :
    ∀ (fuel e : ℕ), 2 ≤ e → e ≤ eq →
      checkPowE8 w sw q fuel (q ^ e) (powSum q e) = true →
      C_COV ≤ sw * powSum q eq - 2 * (w * q ^ eq)
  | 0, _, _, _, hchk => by simp [checkPowE8] at hchk
  | fuel + 1, e, he2, heq, hchk => by
    simp only [checkPowE8] at hchk
    split_ifs at hchk with hlim hgt
    · exfalso
      have hle : w * q ^ e ≤ w * q ^ eq := Nat.mul_le_mul_left w (Nat.pow_le_pow_right hq.pos heq)
      omega
    · have he_eq : e = eq := by
        by_contra hne
        have hlt_e : e < eq := lt_of_le_of_ne heq hne
        set d := w * q ^ e
        have hd_dvd : d ∣ w * q ^ eq := mul_dvd_mul_left w (Nat.pow_dvd_pow q heq)
        have hd_lt : d < w * q ^ eq :=
          Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right hq.one_lt hlt_e) hw
        have hd_def := deficient_sigma_lt (hprim d (Nat.mem_properDivisors.mpr ⟨hd_dvd, hd_lt⟩))
        have hsig_d : sigma 1 d = sw * powSum q e := by
          dsimp [d]
          rw [sigma_mul_coprime (hcop.pow_right e), hsig_w, ← powSum_eq_sigma hq]
        have heq_d : 2 * d = 2 * w * q ^ e := by dsimp [d]; ring
        linarith only [hd_def, hsig_d, heq_d, hgt]
      subst he_eq
      simp only [decide_eq_true_eq] at hchk
      have heq_n : 2 * (w * q ^ e) = 2 * w * q ^ e := by ring
      rw [heq_n]; exact hchk
    · have he_lt : e < eq := by
        by_contra hge
        have he_eq : e = eq := by omega
        subst he_eq
        have heq_n : 2 * (w * q ^ e) = 2 * w * q ^ e := by ring
        rw [heq_n] at hab; omega
      have hchk' : checkPowE8 w sw q fuel (q ^ (e + 1)) (powSum q (e + 1)) = true := by
        rw [pow_succ, powSum]; exact hchk
      exact checkPowE8_sound hq hw hcop hsize hab hsig_w hprim fuel (e + 1) (by omega) he_lt hchk'

lemma checkLeafSmallE_sound {r s t w sw p7 p8 e8 : ℕ}
    (hp8 : p8.Prime) (he8 : 1 ≤ e8) (hw : 0 < w)
    (hp78 : p7 + 2 ≤ p8) (hcop : Nat.Coprime w p8)
    (hsize : w * p8 ^ e8 < LIMIT)
    (hab : 2 * (w * p8 ^ e8) < sw * powSum p8 e8)
    (hsig_w : sigma 1 w = sw)
    (hprim : ∀ d ∈ (w * p8 ^ e8).properDivisors, d.Deficient)
    (hnomod : modKill r s t sw = false)
    (hchk : checkLeafSmallE r s t w sw p7 = true) :
    C_COV ≤ sw * powSum p8 e8 - 2 * (w * p8 ^ e8) := by
  have hdef_w : sw < 2 * w := by
    have hlt : w < w * p8 ^ e8 := by
      have hp1 : 1 < p8 ^ e8 := one_lt_pow₀ hp8.one_lt (by omega)
      calc w = w * 1 := (mul_one w).symm
        _ < w * p8 ^ e8 := Nat.mul_lt_mul_of_pos_left hp1 hw
    have hd := deficient_sigma_lt (hprim w (Nat.mem_properDivisors.mpr ⟨⟨p8 ^ e8, rfl⟩, hlt⟩))
    rwa [hsig_w] at hd
  have hlim_p7 : ¬ (w * (p7 + 2) ≥ LIMIT) := by
    have hle : p7 + 2 ≤ p8 ^ e8 := le_trans hp78 (Nat.le_self_pow (by omega) p8)
    have := Nat.mul_le_mul_left w hle
    omega
  set D := 2 * w - sw
  have hD_pos : 0 < D := by omega
  have hDp8 : D * p8 < 2 * w := by
    have hcore := ab_tail1 hp8.one_lt hp8.one_lt le_rfl hab
    have hsum : sw + D = 2 * w := by omega
    set q1 := p8 - 1
    have hq_eq : p8 = q1 + 1 := by have := hp8.pos; omega
    rw [hq_eq] at hcore ⊢
    have hm1 : (sw + D) * (q1 + 1) = 2 * w * (q1 + 1) := congrArg (· * (q1 + 1)) hsum
    have hex1 : (sw + D) * (q1 + 1) = sw * (q1 + 1) + D * (q1 + 1) := by ring
    have hex2 : 2 * w * (q1 + 1) = 2 * w * q1 + 2 * w := by ring
    omega
  have hDp7 : ¬ (D * (p7 + 2) ≥ 2 * w) := by
    have := Nat.mul_le_mul_left D hp78; omega
  unfold checkLeafSmallE at hchk
  have hnot_def : ¬ (sw ≥ 2 * w) := by omega
  simp only [hlim_p7, hnot_def, hnomod, Bool.false_eq_true, ↓reduceIte] at hchk
  change (if D * (p7 + 2) ≥ 2 * w then true else if D < C_COV then false else _) = true at hchk
  simp only [hDp7, ↓reduceIte] at hchk
  have hD_ge : C_COV ≤ D := by
    by_contra hlt; push Not at hlt
    simp only [hlt, ↓reduceIte, Bool.false_eq_true] at hchk
  have hnot_Dlt : ¬ (D < C_COV) := by omega
  simp only [hnot_Dlt, ↓reduceIte, Bool.and_eq_true] at hchk
  by_cases he8_1 : e8 = 1
  · subst he8_1
    have hps1 : powSum p8 1 = p8 + 1 := by simp [powSum]
    rw [pow_one] at hab hsize ⊢
    rw [hps1] at hab ⊢
    have hE_eq : sw * (p8 + 1) - 2 * (w * p8) = sw - D * p8 := by
      have h1 : sw * (p8 + 1) = sw * p8 + sw := by ring
      have h2 : 2 * (w * p8) = sw * p8 + D * p8 := by
        have hsum : sw + D = 2 * w := by omega
        have := congrArg (· * p8) hsum
        linarith only [this, show (sw + D) * p8 = sw * p8 + D * p8 by ring,
          show 2 * w * p8 = 2 * (w * p8) by ring]
      omega
    rw [hE_eq]
    by_contra hltE; push Not at hltE
    have hDp8_lt : D * p8 < sw := by omega
    have hsw_lt : sw - 1 < D * (p8 + 1) := by
      have : D * (p8 + 1) = D * p8 + D := by ring
      dsimp [C_COV] at hltE hD_ge; omega
    have hp8_eq : (sw - 1) / D = p8 := by
      have hdm := Nat.div_add_mod (sw - 1) D
      have hmlt := Nat.mod_lt (sw - 1) hD_pos
      set k := (sw - 1) / D
      have hk_ge : p8 ≤ k := by
        by_contra hlt; push Not at hlt
        have : D * (k + 1) ≤ D * p8 := Nat.mul_le_mul_left D hlt
        have : D * k + (sw - 1) % D < D * (k + 1) := by rw [mul_add, mul_one]; omega
        omega
      have hk_le : k ≤ p8 := by
        by_contra hgt; push Not at hgt
        have : D * (p8 + 1) ≤ D * k := Nat.mul_le_mul_left D hgt
        omega
      omega
    have hp8_eq' : (sw - 1) / (2 * w - sw) = p8 := hp8_eq
    have hok1 := hchk.1
    simp only [hp8_eq', Bool.or_eq_true, decide_eq_true_eq] at hok1
    dsimp only [D] at hltE
    rcases hok1 with (h1 | h2) | h3 <;> omega
  · have he8_2 : 2 ≤ e8 := by omega
    have hdef_prev : sw * powSum p8 (e8 - 1) < 2 * (w * p8 ^ (e8 - 1)) := by
      set d := w * p8 ^ (e8 - 1)
      have hd_dvd : d ∣ w * p8 ^ e8 := mul_dvd_mul_left w (Nat.pow_dvd_pow p8 (Nat.sub_le e8 1))
      have hd_lt : d < w * p8 ^ e8 :=
        Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right hp8.one_lt (by omega)) hw
      have hd := deficient_sigma_lt (hprim d (Nat.mem_properDivisors.mpr ⟨hd_dvd, hd_lt⟩))
      have hsig_d : sigma 1 d = sw * powSum p8 (e8 - 1) := by
        dsimp [d]
        rw [sigma_mul_coprime (hcop.pow_right _), hsig_w, ← powSum_eq_sigma hp8]
      rwa [hsig_d] at hd
    obtain ⟨hDq_lt, hDq_gt⟩ := unique_q_bounds hp8 he8_2 hdef_w hab hdef_prev
    change D * p8 < 2 * w at hDq_lt
    change 2 * w < D * (p8 + 1) at hDq_gt
    have hmod_ne : (2 * w) % D ≠ 0 := by
      intro hmod0
      have hdiv_eq : D * ((2 * w) / D) = 2 * w := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod0)
      set k := (2 * w) / D
      have hk_gt : p8 < k := Nat.lt_of_mul_lt_mul_left (by linarith only [hDq_lt, hdiv_eq] : D * p8 < D * k)
      have hk_lt : k < p8 + 1 := Nat.lt_of_mul_lt_mul_left (by linarith only [hDq_gt, hdiv_eq] : D * k < D * (p8 + 1))
      omega
    have hp8_eq : (2 * w) / D = p8 := by
      have hdm := Nat.div_add_mod (2 * w) D
      have hmlt := Nat.mod_lt (2 * w) hD_pos
      set k := (2 * w) / D
      have hk_ge : p8 ≤ k := by
        by_contra hlt; push Not at hlt
        have : D * (k + 1) ≤ D * p8 := Nat.mul_le_mul_left D hlt
        have : D * k + (2 * w) % D < D * (k + 1) := by rw [mul_add, mul_one]; omega
        omega
      have hk_le : k ≤ p8 := by
        by_contra hgt; push Not at hgt
        have : D * (p8 + 1) ≤ D * k := Nat.mul_le_mul_left D hgt
        omega
      omega
    have hlim2 : w * p8 * p8 < LIMIT := by
      have hp2 : p8 * p8 ≤ p8 ^ e8 := by
        calc p8 * p8 = p8 ^ 2 := (sq p8).symm
          _ ≤ p8 ^ e8 := Nat.pow_le_pow_right hp8.pos he8_2
      have : w * p8 * p8 ≤ w * p8 ^ e8 := by rw [mul_assoc]; exact Nat.mul_le_mul_left w hp2
      omega
    have hp8_eq' : 2 * w / (2 * w - sw) = p8 := hp8_eq
    have hok2 := hchk.2
    simp only [hp8_eq', Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hok2
    rcases hok2 with ((h1 | h2) | h3) | hpow
    · exact absurd h1 hmod_ne
    · omega
    · omega
    · have hp2_eq : p8 * p8 = p8 ^ 2 := by ring
      have hps2_eq : p8 ^ 2 + p8 + 1 = powSum p8 2 := by simp [powSum]; ring
      rw [hp2_eq, hps2_eq] at hpow
      exact checkPowE8_sound hp8 hw hcop hsize hab hsig_w hprim 40 2 le_rfl he8_2 hpow

-- Direct structural soundness for each loop level of `checkTripleSmallE` and `checkTripleDw`
lemma loopE7SmallE_sound {r s t n6 s6 p7 e7 p8 e8 : ℕ}
    (hp7 : p7.Prime) (hp8 : p8.Prime) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hn6 : 0 < n6) (hp78 : p7 + 2 ≤ p8)
    (hcop67 : Nat.Coprime n6 p7) (hcopw8 : Nat.Coprime (n6 * p7 ^ e7) p8)
    (hsize : n6 * p7 ^ e7 * p8 ^ e8 < LIMIT)
    (hab : 2 * (n6 * p7 ^ e7 * p8 ^ e8) < s6 * powSum p7 e7 * powSum p8 e8)
    (hsig6 : sigma 1 n6 = s6)
    (hprim : ∀ d ∈ (n6 * p7 ^ e7 * p8 ^ e8).properDivisors, d.Deficient)
    (hnomod : modKill r s t (s6 * powSum p7 e7) = false) :
    ∀ (fuel e : ℕ), 1 ≤ e → e ≤ e7 →
      loopE7SmallE r s t n6 s6 p7 fuel (p7 ^ e) (powSum p7 e) = true →
      C_COV ≤ s6 * powSum p7 e7 * powSum p8 e8 - 2 * (n6 * p7 ^ e7 * p8 ^ e8)
  | 0, e, he1, hee7, hchk => by
    exfalso; simp [loopE7SmallE] at hchk
  | fuel + 1, e, he1, hee7, hchk => by
    simp only [loopE7SmallE] at hchk
    split_ifs at hchk with hlim hdef
    · exfalso
      have h1 : p7 ^ e ≤ p7 ^ e7 := Nat.pow_le_pow_right hp7.pos hee7
      have h2 : p7 + 2 ≤ p8 ^ e8 := le_trans hp78 (Nat.le_self_pow (by omega) p8)
      have hle : n6 * p7 ^ e * (p7 + 2) ≤ n6 * p7 ^ e7 * p8 ^ e8 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left n6 h1) h2
      omega
    · exfalso
      set d := n6 * p7 ^ e
      have hd_dvd : d ∣ n6 * p7 ^ e7 * p8 ^ e8 :=
        dvd_mul_of_dvd_left (mul_dvd_mul_left n6 (Nat.pow_dvd_pow p7 hee7)) _
      have hd_lt : d < n6 * p7 ^ e7 * p8 ^ e8 := by
        have h1 : d ≤ n6 * p7 ^ e7 := Nat.mul_le_mul_left n6 (Nat.pow_le_pow_right hp7.pos hee7)
        have hq1 : 1 < p8 ^ e8 := one_lt_pow₀ hp8.one_lt (by omega)
        calc d ≤ n6 * p7 ^ e7 := h1
          _ = n6 * p7 ^ e7 * 1 := (mul_one _).symm
          _ < n6 * p7 ^ e7 * p8 ^ e8 := Nat.mul_lt_mul_of_pos_left hq1 (Nat.mul_pos hn6 (pow_pos hp7.pos e7))
      have hd := deficient_sigma_lt (hprim d (Nat.mem_properDivisors.mpr ⟨hd_dvd, hd_lt⟩))
      have hsig_d : sigma 1 d = s6 * powSum p7 e := by
        dsimp [d]; rw [sigma_mul_coprime (hcop67.pow_right e), hsig6, ← powSum_eq_sigma hp7]
      rw [hsig_d] at hd; omega
    · simp only [Bool.and_eq_true] at hchk
      by_cases he_eq : e = e7
      · subst he_eq
        have hsig_w : sigma 1 (n6 * p7 ^ e) = s6 * powSum p7 e := by
          rw [sigma_mul_coprime (hcop67.pow_right e), hsig6, ← powSum_eq_sigma hp7]
        exact checkLeafSmallE_sound hp8 he8 (Nat.mul_pos hn6 (pow_pos hp7.pos e)) hp78 hcopw8
          hsize hab hsig_w hprim hnomod hchk.1
      · have hchk' : loopE7SmallE r s t n6 s6 p7 fuel (p7 ^ (e + 1)) (powSum p7 (e + 1)) = true := by
          rw [pow_succ, powSum]; exact hchk.2
        exact loopE7SmallE_sound hp7 hp8 he7 he8 hn6 hp78 hcop67 hcopw8 hsize hab hsig6 hprim hnomod
          fuel (e + 1) (by omega) (by omega) hchk'

lemma loopP7SmallE_sound {r s t n6 s6 p7 e7 p8 e8 : ℕ}
    (hp7 : p7.Prime) (hp8 : p8.Prime) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hn6 : 0 < n6) (hp78 : p7 + 2 ≤ p8)
    (hcop67 : Nat.Coprime n6 p7) (hcopw8 : Nat.Coprime (n6 * p7 ^ e7) p8)
    (hsize : n6 * p7 ^ e7 * p8 ^ e8 < LIMIT)
    (hab : 2 * (n6 * p7 ^ e7 * p8 ^ e8) < s6 * powSum p7 e7 * powSum p8 e8)
    (hsig6 : sigma 1 n6 = s6)
    (hprim : ∀ d ∈ (n6 * p7 ^ e7 * p8 ^ e8).properDivisors, d.Deficient)
    (hnomod : modKill r s t (s6 * powSum p7 e7) = false) :
    ∀ {lo : ℕ} (ps : List ℕ), 29 ≤ lo → lo ≤ p7 → PrimeCover lo 149 ps →
      loopP7SmallE r s t n6 s6 ps = true →
      C_COV ≤ s6 * powSum p7 e7 * powSum p8 e8 - 2 * (n6 * p7 ^ e7 * p8 ^ e8)
  | _, [], _, _, _, hchk => by simp [loopP7SmallE] at hchk
  | lo, p0 :: rest, hlo29, hlop7, hcov, hchk => by
    have hp0_ge29 : 29 ≤ p0 := le_trans hlo29 (hcov.2.1 p0 (List.mem_cons_self ..)).1
    have hp0_le_p7 : p0 ≤ p7 := primeCover_head_le hcov hp7 hlop7
    simp only [loopP7SmallE] at hchk
    split_ifs at hchk with hlim habk
    · exfalso
      have h1 : p0 ≤ p7 ^ e7 := le_trans hp0_le_p7 (Nat.le_self_pow (by omega) p7)
      have h2 : p0 + 2 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (by omega) p8)
      have hle : n6 * p0 * (p0 + 2) ≤ n6 * p7 ^ e7 * p8 ^ e8 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left n6 h1) h2
      omega
    · exfalso
      have hlt := ab_tail2 hp7.one_lt hp8.one_lt (by omega : 1 < p0) (by omega : 1 < p0 + 2)
        hp0_le_p7 (by omega) hab
      have : p0 + 2 - 1 = p0 + 1 := by omega
      rw [this] at hlt; omega
    · simp only [Bool.and_eq_true] at hchk
      by_cases heq : p7 = p0
      · subst heq
        have hc : loopE7SmallE r s t n6 s6 p7 40 (p7 ^ 1) (powSum p7 1) = true := by
          simpa only [pow_one, powSum, one_mul] using hchk.1
        exact loopE7SmallE_sound hp7 hp8 he7 he8 hn6 hp78 hcop67 hcopw8 hsize hab hsig6 hprim hnomod
          40 1 le_rfl he7 hc
      · exact loopP7SmallE_sound hp7 hp8 he7 he8 hn6 hp78 hcop67 hcopw8 hsize hab hsig6 hprim hnomod
          rest (by omega) (by omega) (primeCover_tail hcov) hchk.2

lemma loopE6SmallE_sound {r s t nt st p6 e6 p7 e7 p8 e8 : ℕ} {rest : List ℕ}
    (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hnt : 0 < nt) (hp6_ge29 : 29 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (hcop_t6 : Nat.Coprime nt p6)
    (hcop_67 : Nat.Coprime (nt * p6 ^ e6) p7)
    (hcop_w8 : Nat.Coprime (nt * p6 ^ e6 * p7 ^ e7) p8)
    (hsize : nt * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 < LIMIT)
    (hab : 2 * (nt * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) <
      st * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hsigt : sigma 1 nt = st)
    (hprim : ∀ d ∈ (nt * p6 ^ e6 * p7 ^ e7 * p8 ^ e8).properDivisors, d.Deficient)
    (hnomod : modKill r s t (st * powSum p6 e6 * powSum p7 e7) = false)
    (hcov : PrimeCover (p6 + 1) 149 rest) :
    ∀ (fuel e : ℕ), 1 ≤ e → e ≤ e6 →
      loopE6SmallE r s t nt st p6 rest fuel (p6 ^ e) (powSum p6 e) = true →
      C_COV ≤ st * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 -
        2 * (nt * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
  | 0, _, _, _, hchk => by simp [loopE6SmallE] at hchk
  | fuel + 1, e, he1, hee6, hchk => by
    simp only [loopE6SmallE] at hchk
    by_cases hlim : nt * p6 ^ e * (p6 + 2) * (p6 + 4) ≥ LIMIT
    · exfalso
      have h1 : p6 ^ e ≤ p6 ^ e6 := Nat.pow_le_pow_right hp6.pos hee6
      have h2 : p6 + 2 ≤ p7 ^ e7 := le_trans hp67 (Nat.le_self_pow (by omega) p7)
      have h3 : p6 + 4 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (by omega) p8)
      have hle : nt * p6 ^ e * (p6 + 2) * (p6 + 4) ≤ nt * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left nt h1) h2) h3
      omega
    · simp only [hlim, ↓reduceIte] at hchk
      by_cases hdef : st * powSum p6 e ≥ 2 * (nt * p6 ^ e)
      · exfalso
        set d := nt * p6 ^ e
        have hd_dvd : d ∣ nt * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 :=
          dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (mul_dvd_mul_left nt (Nat.pow_dvd_pow p6 hee6)) _) _
        have hd_lt : d < nt * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 := by
          have h1 : d ≤ nt * p6 ^ e6 := Nat.mul_le_mul_left nt (Nat.pow_le_pow_right hp6.pos hee6)
          have hq1 : 1 < p7 ^ e7 * p8 ^ e8 := by
            have : 1 < p7 ^ e7 := one_lt_pow₀ hp7.one_lt (by omega)
            have : 1 ≤ p8 ^ e8 := Nat.one_le_pow e8 p8 hp8.pos
            nlinarith
          calc d ≤ nt * p6 ^ e6 := h1
            _ = nt * p6 ^ e6 * 1 := (mul_one _).symm
            _ < nt * p6 ^ e6 * (p7 ^ e7 * p8 ^ e8) :=
                Nat.mul_lt_mul_of_pos_left hq1 (Nat.mul_pos hnt (pow_pos hp6.pos e6))
            _ = nt * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 := by ring
        have hd := deficient_sigma_lt (hprim d (Nat.mem_properDivisors.mpr ⟨hd_dvd, hd_lt⟩))
        have hsig_d : sigma 1 d = st * powSum p6 e := by
          dsimp [d]; rw [sigma_mul_coprime (hcop_t6.pow_right e), hsigt, ← powSum_eq_sigma hp6]
        rw [hsig_d] at hd; omega
      · simp only [hdef, ↓reduceIte, Bool.and_eq_true] at hchk
        by_cases he_eq : e = e6
        · subst he_eq
          have hnomod6 : modKill r s t (st * powSum p6 e) = false := by
            cases hm : modKill r s t (st * powSum p6 e) with
            | false => rfl
            | true => exact absurd (modKill_mul_right (b := powSum p7 e7) hm) (by rw [hnomod]; decide)
          have hc1 := hchk.1
          simp only [hnomod6, Bool.false_eq_true, ↓reduceIte] at hc1
          have hsig6 : sigma 1 (nt * p6 ^ e) = st * powSum p6 e := by
            rw [sigma_mul_coprime (hcop_t6.pow_right e), hsigt, ← powSum_eq_sigma hp6]
          exact loopP7SmallE_sound hp7 hp8 he7 he8 (Nat.mul_pos hnt (pow_pos hp6.pos e)) hp78
            hcop_67 hcop_w8 hsize hab hsig6 hprim hnomod rest (by omega) (by omega) hcov hc1
        · have hchk' : loopE6SmallE r s t nt st p6 rest fuel (p6 ^ (e + 1)) (powSum p6 (e + 1)) = true := by
            rw [pow_succ, powSum]; exact hchk.2
          exact loopE6SmallE_sound hp6 hp7 hp8 he6 he7 he8 hnt hp6_ge29 hp67 hp78
            hcop_t6 hcop_67 hcop_w8 hsize hab hsigt hprim hnomod hcov fuel (e + 1) (by omega) (by omega) hchk'

lemma loopP6SmallE_sound {r s t nt st p6 e6 p7 e7 p8 e8 : ℕ}
    (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hnt : 0 < nt) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (hcop_t6 : Nat.Coprime nt p6)
    (hcop_67 : Nat.Coprime (nt * p6 ^ e6) p7)
    (hcop_w8 : Nat.Coprime (nt * p6 ^ e6 * p7 ^ e7) p8)
    (hsize : nt * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 < LIMIT)
    (hab : 2 * (nt * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) <
      st * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hsigt : sigma 1 nt = st)
    (hprim : ∀ d ∈ (nt * p6 ^ e6 * p7 ^ e7 * p8 ^ e8).properDivisors, d.Deficient)
    (hnomod : modKill r s t (st * powSum p6 e6 * powSum p7 e7) = false) :
    ∀ {lo : ℕ} (ps : List ℕ), 29 ≤ lo → lo ≤ p6 → PrimeCover lo 149 ps →
      loopP6SmallE r s t nt st ps = true →
      C_COV ≤ st * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 -
        2 * (nt * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
  | _, [], _, _, _, hchk => by simp [loopP6SmallE] at hchk
  | lo, p0 :: rest, hlo29, hlop6, hcov, hchk => by
    have hp0_ge29 : 29 ≤ p0 := le_trans hlo29 (hcov.2.1 p0 (List.mem_cons_self ..)).1
    have hp0_le_p6 : p0 ≤ p6 := primeCover_head_le hcov hp6 hlop6
    simp only [loopP6SmallE] at hchk
    split_ifs at hchk with hlim habk
    · exfalso
      have h1 : p0 ≤ p6 ^ e6 := le_trans hp0_le_p6 (Nat.le_self_pow (by omega) p6)
      have h2 : p0 + 2 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (by omega) p7)
      have h3 : p0 + 4 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (by omega) p8)
      have hle : nt * p0 * (p0 + 2) * (p0 + 4) ≤ nt * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left nt h1) h2) h3
      omega
    · exfalso
      have hlt := ab_tail3 hp6.one_lt hp7.one_lt hp8.one_lt
        (by omega : 1 < p0) (by omega : 1 < p0 + 2) (by omega : 1 < p0 + 4)
        hp0_le_p6 (by omega) (by omega) hab
      have hsub1 : p0 + 2 - 1 = p0 + 1 := by omega
      have hsub2 : p0 + 4 - 1 = p0 + 3 := by omega
      rw [hsub1, hsub2] at hlt; omega
    · simp only [Bool.and_eq_true] at hchk
      by_cases heq : p6 = p0
      · subst heq
        have hc : loopE6SmallE r s t nt st p6 rest 40 (p6 ^ 1) (powSum p6 1) = true := by
          simpa only [pow_one, powSum, one_mul] using hchk.1
        exact loopE6SmallE_sound hp6 hp7 hp8 he6 he7 he8 hnt hp0_ge29 hp67 hp78
          hcop_t6 hcop_67 hcop_w8 hsize hab hsigt hprim hnomod (primeCover_tail hcov) 40 1 le_rfl he6 hc
      · exact loopP6SmallE_sound hp6 hp7 hp8 he6 he7 he8 hnt hp67 hp78
          hcop_t6 hcop_67 hcop_w8 hsize hab hsigt hprim hnomod rest (by omega) (by omega)
          (primeCover_tail hcov) hchk.2

-- Helpers for exponent loops of fixed primes `t, s, r, 13, 3`
lemma mul_one_lt_right {a b : ℕ} (ha : 1 < a) (hb : 0 < b) : 1 < a * b := by
  calc 1 < a := ha
    _ = a * 1 := (mul_one a).symm
    _ ≤ a * b := Nat.mul_le_mul_left a hb

lemma fixed_dvd_lt {a b rem : ℕ} (hb : 0 < b) (hrem : 1 < rem) (hle : a ≤ b) :
    a < b * rem := by
  calc a ≤ b := hle
    _ = b * 1 := (mul_one b).symm
    _ < b * rem := Nat.mul_lt_mul_of_pos_left hrem hb

lemma loopEtSmallE_sound {r s t ns ss et p6 e6 p7 e7 p8 e8 : ℕ} {ps : List ℕ}
    (ht : t.Prime) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (het : 1 ≤ et) (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hns : 0 < ns) (ht23 : 23 ≤ t) (htp6 : t + 2 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (hcop_st : Nat.Coprime ns t) (hcop_t6 : Nat.Coprime (ns * t ^ et) p6)
    (hcop_67 : Nat.Coprime (ns * t ^ et * p6 ^ e6) p7)
    (hcop_w8 : Nat.Coprime (ns * t ^ et * p6 ^ e6 * p7 ^ e7) p8)
    (hsize : ns * t ^ et * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 < LIMIT)
    (hab : 2 * (ns * t ^ et * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) <
      ss * powSum t et * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hsigs : sigma 1 ns = ss)
    (hprim : ∀ d ∈ (ns * t ^ et * p6 ^ e6 * p7 ^ e7 * p8 ^ e8).properDivisors, d.Deficient)
    (hnomod : modKill r s t (ss * powSum t et * powSum p6 e6 * powSum p7 e7) = false)
    (hcov : PrimeCover (max 29 (t + 1)) 149 ps) (hp6_ge29 : 29 ≤ p6) :
    ∀ (fuel e : ℕ), 1 ≤ e → e ≤ et →
      loopEtSmallE r s t ns ss ps fuel (t ^ e) (powSum t e) = true →
      C_COV ≤ ss * powSum t et * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 -
        2 * (ns * t ^ et * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
  | 0, _, _, _, hchk => by simp [loopEtSmallE] at hchk
  | fuel + 1, e, he1, heet, hchk => by
    simp only [loopEtSmallE] at hchk
    by_cases hlim : ns * t ^ e * (t + 2) * (t + 4) * (t + 6) ≥ LIMIT
    · exfalso
      have h1 := Nat.pow_le_pow_right ht.pos heet
      have h2 : t + 2 ≤ p6 ^ e6 := le_trans htp6 (Nat.le_self_pow (by omega) p6)
      have h3 : t + 4 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (by omega) p7)
      have h4 : t + 6 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (by omega) p8)
      have hle : ns * t ^ e * (t + 2) * (t + 4) * (t + 6) ≤ ns * t ^ et * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left ns h1) h2) h3) h4
      omega
    · simp only [hlim, ↓reduceIte] at hchk
      by_cases hdef : ss * powSum t e ≥ 2 * (ns * t ^ e)
      · exfalso
        set d := ns * t ^ e
        have hd_dvd : d ∣ ns * t ^ et * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 :=
          dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (mul_dvd_mul_left ns (Nat.pow_dvd_pow t heet)) _) _) _
        have hd_lt : d < ns * t ^ et * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 := by
          have hrem1 : 1 < p6 ^ e6 * p7 ^ e7 * p8 ^ e8 :=
            mul_one_lt_right (mul_one_lt_right (one_lt_pow₀ hp6.one_lt (by omega)) (pow_pos hp7.pos e7)) (pow_pos hp8.pos e8)
          have h1 := fixed_dvd_lt (Nat.mul_pos hns (pow_pos ht.pos et)) hrem1
            (Nat.mul_le_mul_left ns (Nat.pow_le_pow_right ht.pos heet))
          dsimp only [d]
          linarith only [h1, show ns * t ^ et * (p6 ^ e6 * p7 ^ e7 * p8 ^ e8) =
            ns * t ^ et * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 by ring]
        have hd := deficient_sigma_lt (hprim d (Nat.mem_properDivisors.mpr ⟨hd_dvd, hd_lt⟩))
        have hsig_d : sigma 1 d = ss * powSum t e := by
          dsimp [d]; rw [sigma_mul_coprime (hcop_st.pow_right e), hsigs, ← powSum_eq_sigma ht]
        rw [hsig_d] at hd; omega
      · simp only [hdef, ↓reduceIte, Bool.and_eq_true] at hchk
        by_cases he_eq : e = et
        · subst he_eq
          have hnomodt : modKill r s t (ss * powSum t e) = false := by
            cases hm : modKill r s t (ss * powSum t e) with
            | false => rfl
            | true =>
              have := modKill_mul_right (b := powSum p7 e7) (modKill_mul_right (b := powSum p6 e6) hm)
              rw [hnomod] at this; exact absurd this (by decide)
          have hc1 := hchk.1
          simp only [hnomodt, Bool.false_eq_true, ↓reduceIte] at hc1
          have hsigt : sigma 1 (ns * t ^ e) = ss * powSum t e := by
            rw [sigma_mul_coprime (hcop_st.pow_right e), hsigs, ← powSum_eq_sigma ht]
          exact loopP6SmallE_sound hp6 hp7 hp8 he6 he7 he8 (Nat.mul_pos hns (pow_pos ht.pos e))
            hp67 hp78 hcop_t6 hcop_67 hcop_w8 hsize hab hsigt hprim hnomod ps (by omega) (by omega) hcov hc1
        · have hchk' : loopEtSmallE r s t ns ss ps fuel (t ^ (e + 1)) (powSum t (e + 1)) = true := by
            rw [pow_succ, powSum]; exact hchk.2
          exact loopEtSmallE_sound ht hp6 hp7 hp8 het he6 he7 he8 hns ht23 htp6 hp67 hp78
            hcop_st hcop_t6 hcop_67 hcop_w8 hsize hab hsigs hprim hnomod hcov hp6_ge29
            fuel (e + 1) (by omega) (by omega) hchk'

lemma loopEsSmallE_sound {r s t nr sr es et p6 e6 p7 e7 p8 e8 : ℕ} {ps : List ℕ}
    (hs : s.Prime) (ht : t.Prime) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hes : 1 ≤ es) (het : 1 ≤ et) (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hnr : 0 < nr) (ht23 : 23 ≤ t) (htp6 : t + 2 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (hcop_rs : Nat.Coprime nr s) (hcop_st : Nat.Coprime (nr * s ^ es) t)
    (hcop_t6 : Nat.Coprime (nr * s ^ es * t ^ et) p6)
    (hcop_67 : Nat.Coprime (nr * s ^ es * t ^ et * p6 ^ e6) p7)
    (hcop_w8 : Nat.Coprime (nr * s ^ es * t ^ et * p6 ^ e6 * p7 ^ e7) p8)
    (hsize : nr * s ^ es * t ^ et * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 < LIMIT)
    (hab : 2 * (nr * s ^ es * t ^ et * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) <
      sr * powSum s es * powSum t et * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hsigr : sigma 1 nr = sr)
    (hprim : ∀ d ∈ (nr * s ^ es * t ^ et * p6 ^ e6 * p7 ^ e7 * p8 ^ e8).properDivisors, d.Deficient)
    (hnomod : modKill r s t (sr * powSum s es * powSum t et * powSum p6 e6 * powSum p7 e7) = false)
    (hcov : PrimeCover (max 29 (t + 1)) 149 ps) (hp6_ge29 : 29 ≤ p6) :
    ∀ (fuel e : ℕ), 1 ≤ e → e ≤ es →
      loopEsSmallE r s t nr sr ps fuel (s ^ e) (powSum s e) = true →
      C_COV ≤ sr * powSum s es * powSum t et * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 -
        2 * (nr * s ^ es * t ^ et * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
  | 0, _, _, _, hchk => by simp [loopEsSmallE] at hchk
  | fuel + 1, e, he1, hees, hchk => by
    simp only [loopEsSmallE] at hchk
    by_cases hlim : nr * s ^ e * t * (t + 2) * (t + 4) * (t + 6) ≥ LIMIT
    · exfalso
      have h1 := Nat.pow_le_pow_right hs.pos hees
      have h2 : t ≤ t ^ et := Nat.le_self_pow (by omega) t
      have h3 : t + 2 ≤ p6 ^ e6 := le_trans htp6 (Nat.le_self_pow (by omega) p6)
      have h4 : t + 4 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (by omega) p7)
      have h5 : t + 6 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (by omega) p8)
      have hle : nr * s ^ e * t * (t + 2) * (t + 4) * (t + 6) ≤
          nr * s ^ es * t ^ et * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left nr h1) h2) h3) h4) h5
      omega
    · simp only [hlim, ↓reduceIte] at hchk
      by_cases hdef : sr * powSum s e ≥ 2 * (nr * s ^ e)
      · exfalso
        set d := nr * s ^ e
        have hd_dvd : d ∣ nr * s ^ es * t ^ et * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 :=
          dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (mul_dvd_mul_left nr (Nat.pow_dvd_pow s hees)) _) _) _) _
        have hd_lt : d < nr * s ^ es * t ^ et * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 := by
          have hrem1 : 1 < t ^ et * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 :=
            mul_one_lt_right (mul_one_lt_right (mul_one_lt_right (one_lt_pow₀ ht.one_lt (by omega))
              (pow_pos hp6.pos e6)) (pow_pos hp7.pos e7)) (pow_pos hp8.pos e8)
          have h1 := fixed_dvd_lt (Nat.mul_pos hnr (pow_pos hs.pos es)) hrem1
            (Nat.mul_le_mul_left nr (Nat.pow_le_pow_right hs.pos hees))
          dsimp only [d]
          linarith only [h1, show nr * s ^ es * (t ^ et * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) =
            nr * s ^ es * t ^ et * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 by ring]
        have hd := deficient_sigma_lt (hprim d (Nat.mem_properDivisors.mpr ⟨hd_dvd, hd_lt⟩))
        have hsig_d : sigma 1 d = sr * powSum s e := by
          dsimp [d]; rw [sigma_mul_coprime (hcop_rs.pow_right e), hsigr, ← powSum_eq_sigma hs]
        rw [hsig_d] at hd; omega
      · simp only [hdef, ↓reduceIte, Bool.and_eq_true] at hchk
        by_cases he_eq : e = es
        · subst he_eq
          have hnomods : modKill r s t (sr * powSum s e) = false := by
            cases hm : modKill r s t (sr * powSum s e) with
            | false => rfl
            | true =>
              have := modKill_mul_right (b := powSum p7 e7)
                (modKill_mul_right (b := powSum p6 e6) (modKill_mul_right (b := powSum t et) hm))
              rw [hnomod] at this; exact absurd this (by decide)
          have hc1 := hchk.1
          simp only [hnomods, Bool.false_eq_true, ↓reduceIte] at hc1
          have hc1' : loopEtSmallE r s t (nr * s ^ e) (sr * powSum s e) ps 40 (t ^ 1) (powSum t 1) = true := by
            simpa only [pow_one, powSum, one_mul] using hc1
          have hsigs : sigma 1 (nr * s ^ e) = sr * powSum s e := by
            rw [sigma_mul_coprime (hcop_rs.pow_right e), hsigr, ← powSum_eq_sigma hs]
          exact loopEtSmallE_sound ht hp6 hp7 hp8 het he6 he7 he8 (Nat.mul_pos hnr (pow_pos hs.pos e))
            ht23 htp6 hp67 hp78 hcop_st hcop_t6 hcop_67 hcop_w8 hsize hab hsigs hprim hnomod hcov hp6_ge29
            40 1 le_rfl het hc1'
        · have hchk' : loopEsSmallE r s t nr sr ps fuel (s ^ (e + 1)) (powSum s (e + 1)) = true := by
            rw [pow_succ, powSum]; exact hchk.2
          exact loopEsSmallE_sound hs ht hp6 hp7 hp8 hes het he6 he7 he8 hnr ht23 htp6 hp67 hp78
            hcop_rs hcop_st hcop_t6 hcop_67 hcop_w8 hsize hab hsigr hprim hnomod hcov hp6_ge29
            fuel (e + 1) (by omega) (by omega) hchk'

lemma loopErSmallE_sound {r s t n13 s13 er es et p6 e6 p7 e7 p8 e8 : ℕ} {ps : List ℕ}
    (hr : r.Prime) (hs : s.Prime) (ht : t.Prime) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (her : 1 ≤ er) (hes : 1 ≤ es) (het : 1 ≤ et) (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hn13 : 0 < n13) (ht23 : 23 ≤ t) (htp6 : t + 2 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (hcop_13r : Nat.Coprime n13 r) (hcop_rs : Nat.Coprime (n13 * r ^ er) s)
    (hcop_st : Nat.Coprime (n13 * r ^ er * s ^ es) t)
    (hcop_t6 : Nat.Coprime (n13 * r ^ er * s ^ es * t ^ et) p6)
    (hcop_67 : Nat.Coprime (n13 * r ^ er * s ^ es * t ^ et * p6 ^ e6) p7)
    (hcop_w8 : Nat.Coprime (n13 * r ^ er * s ^ es * t ^ et * p6 ^ e6 * p7 ^ e7) p8)
    (hsize : n13 * r ^ er * s ^ es * t ^ et * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 < LIMIT)
    (hab : 2 * (n13 * r ^ er * s ^ es * t ^ et * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) <
      s13 * powSum r er * powSum s es * powSum t et * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hsig13 : sigma 1 n13 = s13)
    (hprim : ∀ d ∈ (n13 * r ^ er * s ^ es * t ^ et * p6 ^ e6 * p7 ^ e7 * p8 ^ e8).properDivisors, d.Deficient)
    (hnomod : modKill r s t (s13 * powSum r er * powSum s es * powSum t et * powSum p6 e6 * powSum p7 e7) = false)
    (hcov : PrimeCover (max 29 (t + 1)) 149 ps) (hp6_ge29 : 29 ≤ p6) :
    ∀ (fuel e : ℕ), 1 ≤ e → e ≤ er →
      loopErSmallE r s t n13 s13 ps fuel (r ^ e) (powSum r e) = true →
      C_COV ≤ s13 * powSum r er * powSum s es * powSum t et * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 -
        2 * (n13 * r ^ er * s ^ es * t ^ et * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
  | 0, _, _, _, hchk => by simp [loopErSmallE] at hchk
  | fuel + 1, e, he1, heer, hchk => by
    simp only [loopErSmallE] at hchk
    by_cases hlim : n13 * r ^ e * s * t * (t + 2) * (t + 4) * (t + 6) ≥ LIMIT
    · exfalso
      have h1 := Nat.pow_le_pow_right hr.pos heer
      have h2 : s ≤ s ^ es := Nat.le_self_pow (by omega) s
      have h3 : t ≤ t ^ et := Nat.le_self_pow (by omega) t
      have h4 : t + 2 ≤ p6 ^ e6 := le_trans htp6 (Nat.le_self_pow (by omega) p6)
      have h5 : t + 4 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (by omega) p7)
      have h6 : t + 6 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (by omega) p8)
      have hle : n13 * r ^ e * s * t * (t + 2) * (t + 4) * (t + 6) ≤
          n13 * r ^ er * s ^ es * t ^ et * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul (Nat.mul_le_mul_left n13 h1) h2) h3) h4) h5) h6
      omega
    · simp only [hlim, ↓reduceIte] at hchk
      by_cases hdef : s13 * powSum r e ≥ 2 * (n13 * r ^ e)
      · exfalso
        set d := n13 * r ^ e
        have hd_dvd : d ∣ n13 * r ^ er * s ^ es * t ^ et * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 :=
          dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (mul_dvd_mul_left n13 (Nat.pow_dvd_pow r heer)) _) _) _) _) _
        have hd_lt : d < n13 * r ^ er * s ^ es * t ^ et * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 := by
          have hrem1 : 1 < s ^ es * t ^ et * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 :=
            mul_one_lt_right (mul_one_lt_right (mul_one_lt_right (mul_one_lt_right (one_lt_pow₀ hs.one_lt (by omega))
              (pow_pos ht.pos et)) (pow_pos hp6.pos e6)) (pow_pos hp7.pos e7)) (pow_pos hp8.pos e8)
          have h1 := fixed_dvd_lt (Nat.mul_pos hn13 (pow_pos hr.pos er)) hrem1
            (Nat.mul_le_mul_left n13 (Nat.pow_le_pow_right hr.pos heer))
          dsimp only [d]
          linarith only [h1, show n13 * r ^ er * (s ^ es * t ^ et * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) =
            n13 * r ^ er * s ^ es * t ^ et * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 by ring]
        have hd := deficient_sigma_lt (hprim d (Nat.mem_properDivisors.mpr ⟨hd_dvd, hd_lt⟩))
        have hsig_d : sigma 1 d = s13 * powSum r e := by
          dsimp [d]; rw [sigma_mul_coprime (hcop_13r.pow_right e), hsig13, ← powSum_eq_sigma hr]
        rw [hsig_d] at hd; omega
      · simp only [hdef, ↓reduceIte, Bool.and_eq_true] at hchk
        by_cases he_eq : e = er
        · subst he_eq
          have hnomodr : modKill r s t (s13 * powSum r e) = false := by
            cases hm : modKill r s t (s13 * powSum r e) with
            | false => rfl
            | true =>
              have := modKill_mul_right (b := powSum p7 e7)
                (modKill_mul_right (b := powSum p6 e6)
                  (modKill_mul_right (b := powSum t et) (modKill_mul_right (b := powSum s es) hm)))
              rw [hnomod] at this; exact absurd this (by decide)
          have hc1 := hchk.1
          simp only [hnomodr, Bool.false_eq_true, ↓reduceIte] at hc1
          have hc1' : loopEsSmallE r s t (n13 * r ^ e) (s13 * powSum r e) ps 40 (s ^ 1) (powSum s 1) = true := by
            simpa only [pow_one, powSum, one_mul] using hc1
          have hsigr : sigma 1 (n13 * r ^ e) = s13 * powSum r e := by
            rw [sigma_mul_coprime (hcop_13r.pow_right e), hsig13, ← powSum_eq_sigma hr]
          exact loopEsSmallE_sound hs ht hp6 hp7 hp8 hes het he6 he7 he8 (Nat.mul_pos hn13 (pow_pos hr.pos e))
            ht23 htp6 hp67 hp78 hcop_rs hcop_st hcop_t6 hcop_67 hcop_w8 hsize hab hsigr hprim hnomod hcov hp6_ge29
            40 1 le_rfl hes hc1'
        · have hchk' : loopErSmallE r s t n13 s13 ps fuel (r ^ (e + 1)) (powSum r (e + 1)) = true := by
            rw [pow_succ, powSum]; exact hchk.2
          exact loopErSmallE_sound hr hs ht hp6 hp7 hp8 her hes het he6 he7 he8 hn13 ht23 htp6 hp67 hp78
            hcop_13r hcop_rs hcop_st hcop_t6 hcop_67 hcop_w8 hsize hab hsig13 hprim hnomod hcov hp6_ge29
            fuel (e + 1) (by omega) (by omega) hchk'

lemma loopE13SmallE_sound {r s t e3 e13 er es et p6 e6 p7 e7 p8 e8 : ℕ} {ps : List ℕ}
    (hr : r.Prime) (hs : s.Prime) (ht : t.Prime) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (he13 : 1 ≤ e13) (her : 1 ≤ er) (hes : 1 ≤ es) (het : 1 ≤ et) (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (ht23 : 23 ≤ t) (htp6 : t + 2 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (hsex : e3 = 2 ∨ (e3 = 3 ∧ e13 = 1) → s = 19)
    (hcop_13r : Nat.Coprime (3 ^ e3 * 13 ^ e13) r)
    (hcop_rs : Nat.Coprime (3 ^ e3 * 13 ^ e13 * r ^ er) s)
    (hcop_st : Nat.Coprime (3 ^ e3 * 13 ^ e13 * r ^ er * s ^ es) t)
    (hcop_t6 : Nat.Coprime (3 ^ e3 * 13 ^ e13 * r ^ er * s ^ es * t ^ et) p6)
    (hcop_67 : Nat.Coprime (3 ^ e3 * 13 ^ e13 * r ^ er * s ^ es * t ^ et * p6 ^ e6) p7)
    (hcop_w8 : Nat.Coprime (3 ^ e3 * 13 ^ e13 * r ^ er * s ^ es * t ^ et * p6 ^ e6 * p7 ^ e7) p8)
    (hsize : 3 ^ e3 * 13 ^ e13 * r ^ er * s ^ es * t ^ et * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 < LIMIT)
    (hab : 2 * (3 ^ e3 * 13 ^ e13 * r ^ er * s ^ es * t ^ et * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) <
      powSum 3 e3 * powSum 13 e13 * powSum r er * powSum s es * powSum t et * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hprim : ∀ d ∈ (3 ^ e3 * 13 ^ e13 * r ^ er * s ^ es * t ^ et * p6 ^ e6 * p7 ^ e7 * p8 ^ e8).properDivisors, d.Deficient)
    (hnomod : modKill r s t (powSum 3 e3 * powSum 13 e13 * powSum r er * powSum s es * powSum t et * powSum p6 e6 * powSum p7 e7) = false)
    (hcov : PrimeCover (max 29 (t + 1)) 149 ps) (hp6_ge29 : 29 ≤ p6) :
    ∀ (fuel e : ℕ), 1 ≤ e → e ≤ e13 → e13 < e + fuel →
      loopE13SmallE r s t e3 (3 ^ e3) (powSum 3 e3) ps fuel e (13 ^ e) (powSum 13 e) = true →
      C_COV ≤ powSum 3 e3 * powSum 13 e13 * powSum r er * powSum s es * powSum t et * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 -
        2 * (3 ^ e3 * 13 ^ e13 * r ^ er * s ^ es * t ^ et * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
  | 0, _, _, hee13, hfuel, _ => by omega
  | fuel + 1, e, he1, hee13, hfuel, hchk => by
    have h13p : Nat.Prime 13 := by decide
    simp only [loopE13SmallE] at hchk
    by_cases hlim : 3 ^ e3 * 13 ^ e * r * s * t * (t + 2) * (t + 4) * (t + 6) ≥ LIMIT
    · exfalso
      have h1 := Nat.pow_le_pow_right (by omega : 0 < 13) hee13
      have h2 : r ≤ r ^ er := Nat.le_self_pow (by omega) r
      have h3 : s ≤ s ^ es := Nat.le_self_pow (by omega) s
      have h4 : t ≤ t ^ et := Nat.le_self_pow (by omega) t
      have h5 : t + 2 ≤ p6 ^ e6 := le_trans htp6 (Nat.le_self_pow (by omega) p6)
      have h6 : t + 4 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (by omega) p7)
      have h7 : t + 6 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (by omega) p8)
      have hle : 3 ^ e3 * 13 ^ e * r * s * t * (t + 2) * (t + 4) * (t + 6) ≤
          3 ^ e3 * 13 ^ e13 * r ^ er * s ^ es * t ^ et * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul (Nat.mul_le_mul_left (3 ^ e3) h1) h2) h3) h4) h5) h6) h7
      omega
    · simp only [hlim, ↓reduceIte] at hchk
      by_cases hdef : powSum 3 e3 * powSum 13 e ≥ 2 * (3 ^ e3 * 13 ^ e)
      · exfalso
        set d := 3 ^ e3 * 13 ^ e
        have hd_dvd : d ∣ 3 ^ e3 * 13 ^ e13 * r ^ er * s ^ es * t ^ et * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 :=
          dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (mul_dvd_mul_left (3 ^ e3) (Nat.pow_dvd_pow 13 hee13)) _) _) _) _) _) _
        have hd_lt : d < 3 ^ e3 * 13 ^ e13 * r ^ er * s ^ es * t ^ et * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 := by
          have hrem1 : 1 < r ^ er * s ^ es * t ^ et * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 :=
            mul_one_lt_right (mul_one_lt_right (mul_one_lt_right (mul_one_lt_right (mul_one_lt_right
              (one_lt_pow₀ hr.one_lt (by omega)) (pow_pos hs.pos es)) (pow_pos ht.pos et))
              (pow_pos hp6.pos e6)) (pow_pos hp7.pos e7)) (pow_pos hp8.pos e8)
          have h1 := fixed_dvd_lt (Nat.mul_pos (pow_pos (by omega : 0 < 3) e3) (pow_pos (by omega : 0 < 13) e13)) hrem1
            (Nat.mul_le_mul_left (3 ^ e3) (Nat.pow_le_pow_right (by omega : 0 < 13) hee13))
          dsimp only [d]
          linarith only [h1, show 3 ^ e3 * 13 ^ e13 * (r ^ er * s ^ es * t ^ et * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) =
            3 ^ e3 * 13 ^ e13 * r ^ er * s ^ es * t ^ et * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 by ring]
        have hd := deficient_sigma_lt (hprim d (Nat.mem_properDivisors.mpr ⟨hd_dvd, hd_lt⟩))
        have hcop3_13 : Nat.Coprime (3 ^ e3) (13 ^ e) := coprime_pow_of_lt Nat.prime_three h13p (by omega)
        have hsig_d : sigma 1 d = powSum 3 e3 * powSum 13 e := by
          dsimp [d]; rw [sigma_mul_coprime hcop3_13, ← powSum_eq_sigma Nat.prime_three, ← powSum_eq_sigma h13p]
        rw [hsig_d] at hd; omega
      · simp only [hdef, ↓reduceIte, Bool.and_eq_true] at hchk
        by_cases he_eq : e = e13
        · subst he_eq
          have hnoskip : ((e3 == 2 || (e3 == 3 && e == 1)) && decide (s != 19)) = false := by
            simp only [Bool.and_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne,
              decide_eq_false_iff_not, bne_iff_ne, not_not]
            by_cases hc : e3 = 2 ∨ (e3 = 3 ∧ e = 1)
            · exact Or.inr (hsex hc)
            · push Not at hc
              left
              refine ⟨hc.1, ?_⟩
              by_cases h3 : e3 = 3
              · exact Or.inr (hc.2 h3)
              · exact Or.inl h3
          have hnomod13 : modKill r s t (powSum 3 e3 * powSum 13 e) = false := by
            cases hm : modKill r s t (powSum 3 e3 * powSum 13 e) with
            | false => rfl
            | true =>
              have := modKill_mul_right (b := powSum p7 e7) (modKill_mul_right (b := powSum p6 e6)
                (modKill_mul_right (b := powSum t et) (modKill_mul_right (b := powSum s es)
                  (modKill_mul_right (b := powSum r er) hm))))
              rw [hnomod] at this; exact absurd this (by decide)
          have hc1 := hchk.1
          simp only [hnoskip, hnomod13, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hc1
          have hc1' : loopErSmallE r s t (3 ^ e3 * 13 ^ e) (powSum 3 e3 * powSum 13 e) ps 40 (r ^ 1) (powSum r 1) = true := by
            simpa only [pow_one, powSum, one_mul] using hc1
          have hcop3_13 : Nat.Coprime (3 ^ e3) (13 ^ e) := coprime_pow_of_lt Nat.prime_three h13p (by omega)
          have hsig13 : sigma 1 (3 ^ e3 * 13 ^ e) = powSum 3 e3 * powSum 13 e := by
            rw [sigma_mul_coprime hcop3_13, ← powSum_eq_sigma Nat.prime_three, ← powSum_eq_sigma h13p]
          exact loopErSmallE_sound hr hs ht hp6 hp7 hp8 her hes het he6 he7 he8
            (Nat.mul_pos (pow_pos (by omega) e3) (pow_pos (by omega) e)) ht23 htp6 hp67 hp78
            hcop_13r hcop_rs hcop_st hcop_t6 hcop_67 hcop_w8 hsize hab hsig13 hprim hnomod hcov hp6_ge29
            40 1 le_rfl her hc1'
        · have hchk' : loopE13SmallE r s t e3 (3 ^ e3) (powSum 3 e3) ps fuel (e + 1) (13 ^ (e + 1)) (powSum 13 (e + 1)) = true := by
            rw [pow_succ, powSum]; exact hchk.2
          exact loopE13SmallE_sound hr hs ht hp6 hp7 hp8 he13 her hes het he6 he7 he8
            ht23 htp6 hp67 hp78 hsex hcop_13r hcop_rs hcop_st hcop_t6 hcop_67 hcop_w8
            hsize hab hprim hnomod hcov hp6_ge29 fuel (e + 1) (by omega) (by omega) (by omega) hchk'

lemma loopE3SmallE_sound {r s t e3 e13 er es et p6 e6 p7 e7 p8 e8 : ℕ} {ps : List ℕ}
    (hr : r.Prime) (hs : s.Prime) (ht : t.Prime) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (he13 : 1 ≤ e13) (he13_le : e13 ≤ 10)
    (her : 1 ≤ er) (hes : 1 ≤ es) (het : 1 ≤ et) (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (ht23 : 23 ≤ t) (htp6 : t + 2 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (hsex : e3 = 2 ∨ (e3 = 3 ∧ e13 = 1) → s = 19)
    (hcop_13r : Nat.Coprime (3 ^ e3 * 13 ^ e13) r)
    (hcop_rs : Nat.Coprime (3 ^ e3 * 13 ^ e13 * r ^ er) s)
    (hcop_st : Nat.Coprime (3 ^ e3 * 13 ^ e13 * r ^ er * s ^ es) t)
    (hcop_t6 : Nat.Coprime (3 ^ e3 * 13 ^ e13 * r ^ er * s ^ es * t ^ et) p6)
    (hcop_67 : Nat.Coprime (3 ^ e3 * 13 ^ e13 * r ^ er * s ^ es * t ^ et * p6 ^ e6) p7)
    (hcop_w8 : Nat.Coprime (3 ^ e3 * 13 ^ e13 * r ^ er * s ^ es * t ^ et * p6 ^ e6 * p7 ^ e7) p8)
    (hsize : 3 ^ e3 * 13 ^ e13 * r ^ er * s ^ es * t ^ et * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 < LIMIT)
    (hab : 2 * (3 ^ e3 * 13 ^ e13 * r ^ er * s ^ es * t ^ et * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) <
      powSum 3 e3 * powSum 13 e13 * powSum r er * powSum s es * powSum t et * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hprim : ∀ d ∈ (3 ^ e3 * 13 ^ e13 * r ^ er * s ^ es * t ^ et * p6 ^ e6 * p7 ^ e7 * p8 ^ e8).properDivisors, d.Deficient)
    (hnomod : modKill r s t (powSum 3 e3 * powSum 13 e13 * powSum r er * powSum s es * powSum t et * powSum p6 e6 * powSum p7 e7) = false)
    (hcov : PrimeCover (max 29 (t + 1)) 149 ps) (hp6_ge29 : 29 ≤ p6) :
    ∀ (fuel e : ℕ), e ≤ e3 → e3 < e + fuel →
      loopE3SmallE r s t ps fuel e (3 ^ e) (powSum 3 e) = true →
      C_COV ≤ powSum 3 e3 * powSum 13 e13 * powSum r er * powSum s es * powSum t et * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 -
        2 * (3 ^ e3 * 13 ^ e13 * r ^ er * s ^ es * t ^ et * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
  | 0, _, hee3, hfuel, _ => by omega
  | fuel + 1, e, hee3, hfuel, hchk => by
    simp only [loopE3SmallE] at hchk
    by_cases hlim : 3 ^ e * 13 * r * s * t * (t + 2) * (t + 4) * (t + 6) ≥ LIMIT
    · exfalso
      have h1 := Nat.pow_le_pow_right (by omega : 0 < 3) hee3
      have h2 : 13 ≤ 13 ^ e13 := Nat.le_self_pow (by omega) 13
      have h3 : r ≤ r ^ er := Nat.le_self_pow (by omega) r
      have h4 : s ≤ s ^ es := Nat.le_self_pow (by omega) s
      have h5 : t ≤ t ^ et := Nat.le_self_pow (by omega) t
      have h6 : t + 2 ≤ p6 ^ e6 := le_trans htp6 (Nat.le_self_pow (by omega) p6)
      have h7 : t + 4 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (by omega) p7)
      have h8 : t + 6 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (by omega) p8)
      have hle : 3 ^ e * 13 * r * s * t * (t + 2) * (t + 4) * (t + 6) ≤
          3 ^ e3 * 13 ^ e13 * r ^ er * s ^ es * t ^ et * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4) h5) h6) h7) h8
      omega
    · simp only [hlim, ↓reduceIte, Bool.and_eq_true] at hchk
      by_cases he_eq : e = e3
      · subst he_eq
        have hnomod3 : modKill r s t (powSum 3 e) = false := by
          cases hm : modKill r s t (powSum 3 e) with
          | false => rfl
          | true =>
            have := modKill_mul_right (b := powSum p7 e7) (modKill_mul_right (b := powSum p6 e6)
              (modKill_mul_right (b := powSum t et) (modKill_mul_right (b := powSum s es)
                (modKill_mul_right (b := powSum r er) (modKill_mul_right (b := powSum 13 e13) hm)))))
            rw [hnomod] at this; exact absurd this (by decide)
        have hc1 := hchk.1
        simp only [hnomod3, Bool.false_eq_true, ↓reduceIte] at hc1
        have hc1' : loopE13SmallE r s t e (3 ^ e) (powSum 3 e) ps 10 1 (13 ^ 1) (powSum 13 1) = true := by
          simpa only [pow_one, powSum] using hc1
        exact loopE13SmallE_sound hr hs ht hp6 hp7 hp8 he13 her hes het he6 he7 he8
          ht23 htp6 hp67 hp78 hsex hcop_13r hcop_rs hcop_st hcop_t6 hcop_67 hcop_w8
          hsize hab hprim hnomod hcov hp6_ge29 10 1 le_rfl he13 (by omega) hc1'
      · have hchk' : loopE3SmallE r s t ps fuel (e + 1) (3 ^ (e + 1)) (powSum 3 (e + 1)) = true := by
          rw [pow_succ, powSum]; exact hchk.2
        exact loopE3SmallE_sound hr hs ht hp6 hp7 hp8 he13 he13_le her hes het he6 he7 he8
          ht23 htp6 hp67 hp78 hsex hcop_13r hcop_rs hcop_st hcop_t6 hcop_67 hcop_w8
          hsize hab hprim hnomod hcov hp6_ge29 fuel (e + 1) (by omega) (by omega) hchk'

-- Soundness of `checkTripleDw` (proves 200 <= 2*w - sigma 1 w whenever w < W_LIM)
lemma loopE7Dw_sound {n6 s6 p7 e7 p8 e8 : ℕ}
    (hp7 : p7.Prime) (hp8 : p8.Prime) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hn6 : 0 < n6) (hcop67 : Nat.Coprime n6 p7)
    (hw_lim : n6 * p7 ^ e7 < W_LIM)
    (hsig6 : sigma 1 n6 = s6)
    (hprim : ∀ d ∈ (n6 * p7 ^ e7 * p8 ^ e8).properDivisors, d.Deficient) :
    ∀ (fuel e : ℕ), 1 ≤ e → e ≤ e7 →
      loopE7Dw n6 s6 p7 fuel (p7 ^ e) (powSum p7 e) = true →
      200 ≤ 2 * (n6 * p7 ^ e7) - s6 * powSum p7 e7
  | 0, _, _, _, hchk => by simp [loopE7Dw] at hchk
  | fuel + 1, e, he1, hee7, hchk => by
    simp only [loopE7Dw] at hchk
    split_ifs at hchk with hlim hdef
    · exfalso
      have h1 : n6 * p7 ^ e ≤ n6 * p7 ^ e7 := Nat.mul_le_mul_left n6 (Nat.pow_le_pow_right hp7.pos hee7)
      omega
    · exfalso
      set d := n6 * p7 ^ e
      have hd_dvd : d ∣ n6 * p7 ^ e7 * p8 ^ e8 :=
        dvd_mul_of_dvd_left (mul_dvd_mul_left n6 (Nat.pow_dvd_pow p7 hee7)) _
      have hd_lt : d < n6 * p7 ^ e7 * p8 ^ e8 :=
        fixed_dvd_lt (Nat.mul_pos hn6 (pow_pos hp7.pos e7))
          (one_lt_pow₀ hp8.one_lt (by omega)) (Nat.mul_le_mul_left n6 (Nat.pow_le_pow_right hp7.pos hee7))
      have hd := deficient_sigma_lt (hprim d (Nat.mem_properDivisors.mpr ⟨hd_dvd, hd_lt⟩))
      have hsig_d : sigma 1 d = s6 * powSum p7 e := by
        dsimp [d]; rw [sigma_mul_coprime (hcop67.pow_right e), hsig6, ← powSum_eq_sigma hp7]
      rw [hsig_d] at hd; omega
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      by_cases he_eq : e = e7
      · subst he_eq; exact hchk.1
      · have hchk' : loopE7Dw n6 s6 p7 fuel (p7 ^ (e + 1)) (powSum p7 (e + 1)) = true := by
          rw [pow_succ, powSum]; exact hchk.2
        exact loopE7Dw_sound hp7 hp8 he7 he8 hn6 hcop67 hw_lim hsig6 hprim fuel (e + 1) (by omega) (by omega) hchk'

lemma loopP7Dw_sound {n6 s6 p7 e7 p8 e8 : ℕ}
    (hp7 : p7.Prime) (hp8 : p8.Prime) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hn6 : 0 < n6) (hp78 : p7 + 2 ≤ p8) (hcop67 : Nat.Coprime n6 p7)
    (hw_lim : n6 * p7 ^ e7 < W_LIM)
    (hab : 2 * (n6 * p7 ^ e7 * p8 ^ e8) < s6 * powSum p7 e7 * powSum p8 e8)
    (hsig6 : sigma 1 n6 = s6)
    (hprim : ∀ d ∈ (n6 * p7 ^ e7 * p8 ^ e8).properDivisors, d.Deficient) :
    ∀ {lo : ℕ} (ps : List ℕ), 29 ≤ lo → lo ≤ p7 → PrimeCover lo 149 ps →
      loopP7Dw n6 s6 ps = true →
      200 ≤ 2 * (n6 * p7 ^ e7) - s6 * powSum p7 e7
  | _, [], _, _, _, hchk => by simp [loopP7Dw] at hchk
  | lo, p0 :: rest, hlo29, hlop7, hcov, hchk => by
    have hp0_ge29 : 29 ≤ p0 := le_trans hlo29 (hcov.2.1 p0 (List.mem_cons_self ..)).1
    have hp0_le_p7 : p0 ≤ p7 := primeCover_head_le hcov hp7 hlop7
    simp only [loopP7Dw] at hchk
    split_ifs at hchk with hlim habk
    · exfalso
      have hle : n6 * p0 ≤ n6 * p7 ^ e7 := Nat.mul_le_mul_left n6 (le_trans hp0_le_p7 (Nat.le_self_pow (by omega) p7))
      omega
    · exfalso
      have hlt := ab_tail2 hp7.one_lt hp8.one_lt (by omega : 1 < p0) (by omega : 1 < p0 + 2)
        hp0_le_p7 (by omega) hab
      have : p0 + 2 - 1 = p0 + 1 := by omega
      rw [this] at hlt; omega
    · simp only [Bool.and_eq_true] at hchk
      by_cases heq : p7 = p0
      · subst heq
        have hc : loopE7Dw n6 s6 p7 30 (p7 ^ 1) (powSum p7 1) = true := by
          simpa only [pow_one, powSum, one_mul] using hchk.1
        exact loopE7Dw_sound hp7 hp8 he7 he8 hn6 hcop67 hw_lim hsig6 hprim 30 1 le_rfl he7 hc
      · exact loopP7Dw_sound hp7 hp8 he7 he8 hn6 hp78 hcop67 hw_lim hab hsig6 hprim
          rest (by omega) (by omega) (primeCover_tail hcov) hchk.2

lemma loopE6Dw_sound {nt st p6 e6 p7 e7 p8 e8 : ℕ} {rest : List ℕ}
    (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hnt : 0 < nt) (hp6_ge29 : 29 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (hcop_t6 : Nat.Coprime nt p6) (hcop_67 : Nat.Coprime (nt * p6 ^ e6) p7)
    (hw_lim : nt * p6 ^ e6 * p7 ^ e7 < W_LIM)
    (hab : 2 * (nt * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) <
      st * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hsigt : sigma 1 nt = st)
    (hprim : ∀ d ∈ (nt * p6 ^ e6 * p7 ^ e7 * p8 ^ e8).properDivisors, d.Deficient)
    (hcov : PrimeCover (p6 + 1) 149 rest) :
    ∀ (fuel e : ℕ), 1 ≤ e → e ≤ e6 →
      loopE6Dw nt st p6 rest fuel (p6 ^ e) (powSum p6 e) = true →
      200 ≤ 2 * (nt * p6 ^ e6 * p7 ^ e7) - st * powSum p6 e6 * powSum p7 e7
  | 0, _, _, _, hchk => by simp [loopE6Dw] at hchk
  | fuel + 1, e, he1, hee6, hchk => by
    simp only [loopE6Dw] at hchk
    split_ifs at hchk with hlim hdef
    · exfalso
      have h1 := Nat.pow_le_pow_right hp6.pos hee6
      have h2 : p6 + 2 ≤ p7 ^ e7 := le_trans hp67 (Nat.le_self_pow (by omega) p7)
      have hle : nt * p6 ^ e * (p6 + 2) ≤ nt * p6 ^ e6 * p7 ^ e7 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left nt h1) h2
      omega
    · exfalso
      set d := nt * p6 ^ e
      have hd_dvd : d ∣ nt * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 :=
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (mul_dvd_mul_left nt (Nat.pow_dvd_pow p6 hee6)) _) _
      have hd_lt : d < nt * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 := by
        have hrem1 : 1 < p7 ^ e7 * p8 ^ e8 := by
          have : 1 < p7 ^ e7 := one_lt_pow₀ hp7.one_lt (by omega)
          have : 1 ≤ p8 ^ e8 := Nat.one_le_pow e8 p8 hp8.pos
          nlinarith
        have h1 := fixed_dvd_lt (Nat.mul_pos hnt (pow_pos hp6.pos e6))
          hrem1 (Nat.mul_le_mul_left nt (Nat.pow_le_pow_right hp6.pos hee6))
        dsimp only [d]
        linarith only [h1, show nt * p6 ^ e6 * (p7 ^ e7 * p8 ^ e8) = nt * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 by ring]
      have hd := deficient_sigma_lt (hprim d (Nat.mem_properDivisors.mpr ⟨hd_dvd, hd_lt⟩))
      have hsig_d : sigma 1 d = st * powSum p6 e := by
        dsimp [d]; rw [sigma_mul_coprime (hcop_t6.pow_right e), hsigt, ← powSum_eq_sigma hp6]
      rw [hsig_d] at hd; omega
    · simp only [Bool.and_eq_true] at hchk
      by_cases he_eq : e = e6
      · subst he_eq
        have hsig6 : sigma 1 (nt * p6 ^ e) = st * powSum p6 e := by
          rw [sigma_mul_coprime (hcop_t6.pow_right e), hsigt, ← powSum_eq_sigma hp6]
        exact loopP7Dw_sound hp7 hp8 he7 he8 (Nat.mul_pos hnt (pow_pos hp6.pos e)) hp78 hcop_67
          hw_lim hab hsig6 hprim rest (by omega) (by omega) hcov hchk.1
      · have hchk' : loopE6Dw nt st p6 rest fuel (p6 ^ (e + 1)) (powSum p6 (e + 1)) = true := by
          rw [pow_succ, powSum]; exact hchk.2
        exact loopE6Dw_sound hp6 hp7 hp8 he6 he7 he8 hnt hp6_ge29 hp67 hp78 hcop_t6 hcop_67
          hw_lim hab hsigt hprim hcov fuel (e + 1) (by omega) (by omega) hchk'

lemma loopP6Dw_sound {nt st p6 e6 p7 e7 p8 e8 : ℕ}
    (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hnt : 0 < nt) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (hcop_t6 : Nat.Coprime nt p6) (hcop_67 : Nat.Coprime (nt * p6 ^ e6) p7)
    (hw_lim : nt * p6 ^ e6 * p7 ^ e7 < W_LIM)
    (hab : 2 * (nt * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) <
      st * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hsigt : sigma 1 nt = st)
    (hprim : ∀ d ∈ (nt * p6 ^ e6 * p7 ^ e7 * p8 ^ e8).properDivisors, d.Deficient) :
    ∀ {lo : ℕ} (ps : List ℕ), 29 ≤ lo → lo ≤ p6 → PrimeCover lo 149 ps →
      loopP6Dw nt st ps = true →
      200 ≤ 2 * (nt * p6 ^ e6 * p7 ^ e7) - st * powSum p6 e6 * powSum p7 e7
  | _, [], _, _, _, hchk => by simp [loopP6Dw] at hchk
  | lo, p0 :: rest, hlo29, hlop6, hcov, hchk => by
    have hp0_ge29 : 29 ≤ p0 := le_trans hlo29 (hcov.2.1 p0 (List.mem_cons_self ..)).1
    have hp0_le_p6 : p0 ≤ p6 := primeCover_head_le hcov hp6 hlop6
    simp only [loopP6Dw] at hchk
    split_ifs at hchk with hlim habk
    · exfalso
      have h1 : p0 ≤ p6 ^ e6 := le_trans hp0_le_p6 (Nat.le_self_pow (by omega) p6)
      have h2 : p0 + 2 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (by omega) p7)
      have hle : nt * p0 * (p0 + 2) ≤ nt * p6 ^ e6 * p7 ^ e7 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left nt h1) h2
      omega
    · exfalso
      have hlt := ab_tail3 hp6.one_lt hp7.one_lt hp8.one_lt
        (by omega : 1 < p0) (by omega : 1 < p0 + 2) (by omega : 1 < p0 + 4)
        hp0_le_p6 (by omega) (by omega) hab
      have hsub1 : p0 + 2 - 1 = p0 + 1 := by omega
      have hsub2 : p0 + 4 - 1 = p0 + 3 := by omega
      rw [hsub1, hsub2] at hlt; omega
    · simp only [Bool.and_eq_true] at hchk
      by_cases heq : p6 = p0
      · subst heq
        have hc : loopE6Dw nt st p6 rest 30 (p6 ^ 1) (powSum p6 1) = true := by
          simpa only [pow_one, powSum, one_mul] using hchk.1
        exact loopE6Dw_sound hp6 hp7 hp8 he6 he7 he8 hnt hp0_ge29 hp67 hp78 hcop_t6 hcop_67
          hw_lim hab hsigt hprim (primeCover_tail hcov) 30 1 le_rfl he6 hc
      · exact loopP6Dw_sound hp6 hp7 hp8 he6 he7 he8 hnt hp67 hp78 hcop_t6 hcop_67
          hw_lim hab hsigt hprim rest (by omega) (by omega) (primeCover_tail hcov) hchk.2

lemma loopEtDw_sound {t ns ss et p6 e6 p7 e7 p8 e8 : ℕ} {ps : List ℕ}
    (ht : t.Prime) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (het : 1 ≤ et) (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hns : 0 < ns) (htp6 : t + 2 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (hcop_st : Nat.Coprime ns t) (hcop_t6 : Nat.Coprime (ns * t ^ et) p6)
    (hcop_67 : Nat.Coprime (ns * t ^ et * p6 ^ e6) p7)
    (hw_lim : ns * t ^ et * p6 ^ e6 * p7 ^ e7 < W_LIM)
    (hab : 2 * (ns * t ^ et * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) <
      ss * powSum t et * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hsigs : sigma 1 ns = ss)
    (hprim : ∀ d ∈ (ns * t ^ et * p6 ^ e6 * p7 ^ e7 * p8 ^ e8).properDivisors, d.Deficient)
    (hcov : PrimeCover (max 29 (t + 1)) 149 ps) (hp6_ge29 : 29 ≤ p6) :
    ∀ (fuel e : ℕ), 1 ≤ e → e ≤ et →
      loopEtDw t ns ss ps fuel (t ^ e) (powSum t e) = true →
      200 ≤ 2 * (ns * t ^ et * p6 ^ e6 * p7 ^ e7) - ss * powSum t et * powSum p6 e6 * powSum p7 e7
  | 0, _, _, _, hchk => by simp [loopEtDw] at hchk
  | fuel + 1, e, he1, heet, hchk => by
    simp only [loopEtDw] at hchk
    split_ifs at hchk with hlim hdef
    · exfalso
      have h1 := Nat.pow_le_pow_right ht.pos heet
      have h2 : t + 2 ≤ p6 ^ e6 := le_trans htp6 (Nat.le_self_pow (by omega) p6)
      have h3 : t + 4 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (by omega) p7)
      have hle : ns * t ^ e * (t + 2) * (t + 4) ≤ ns * t ^ et * p6 ^ e6 * p7 ^ e7 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left ns h1) h2) h3
      omega
    · exfalso
      set d := ns * t ^ e
      have hd_dvd : d ∣ ns * t ^ et * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 :=
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (mul_dvd_mul_left ns (Nat.pow_dvd_pow t heet)) _) _) _
      have hd_lt : d < ns * t ^ et * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 := by
        have hrem1 : 1 < p6 ^ e6 * p7 ^ e7 * p8 ^ e8 :=
          mul_one_lt_right (mul_one_lt_right (one_lt_pow₀ hp6.one_lt (by omega)) (pow_pos hp7.pos e7)) (pow_pos hp8.pos e8)
        have h1 := fixed_dvd_lt (Nat.mul_pos hns (pow_pos ht.pos et))
          hrem1 (Nat.mul_le_mul_left ns (Nat.pow_le_pow_right ht.pos heet))
        dsimp only [d]
        linarith only [h1, show ns * t ^ et * (p6 ^ e6 * p7 ^ e7 * p8 ^ e8) =
          ns * t ^ et * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 by ring]
      have hd := deficient_sigma_lt (hprim d (Nat.mem_properDivisors.mpr ⟨hd_dvd, hd_lt⟩))
      have hsig_d : sigma 1 d = ss * powSum t e := by
        dsimp [d]; rw [sigma_mul_coprime (hcop_st.pow_right e), hsigs, ← powSum_eq_sigma ht]
      rw [hsig_d] at hd; omega
    · simp only [Bool.and_eq_true] at hchk
      by_cases he_eq : e = et
      · subst he_eq
        have hsigt : sigma 1 (ns * t ^ e) = ss * powSum t e := by
          rw [sigma_mul_coprime (hcop_st.pow_right e), hsigs, ← powSum_eq_sigma ht]
        exact loopP6Dw_sound hp6 hp7 hp8 he6 he7 he8 (Nat.mul_pos hns (pow_pos ht.pos e))
          hp67 hp78 hcop_t6 hcop_67 hw_lim hab hsigt hprim ps (by omega) (by omega) hcov hchk.1
      · have hchk' : loopEtDw t ns ss ps fuel (t ^ (e + 1)) (powSum t (e + 1)) = true := by
          rw [pow_succ, powSum]; exact hchk.2
        exact loopEtDw_sound ht hp6 hp7 hp8 het he6 he7 he8 hns htp6 hp67 hp78
          hcop_st hcop_t6 hcop_67 hw_lim hab hsigs hprim hcov hp6_ge29 fuel (e + 1) (by omega) (by omega) hchk'

lemma loopEsDw_sound {s t nr sr es et p6 e6 p7 e7 p8 e8 : ℕ} {ps : List ℕ}
    (hs : s.Prime) (ht : t.Prime) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hes : 1 ≤ es) (het : 1 ≤ et) (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hnr : 0 < nr) (htp6 : t + 2 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (hcop_rs : Nat.Coprime nr s) (hcop_st : Nat.Coprime (nr * s ^ es) t)
    (hcop_t6 : Nat.Coprime (nr * s ^ es * t ^ et) p6)
    (hcop_67 : Nat.Coprime (nr * s ^ es * t ^ et * p6 ^ e6) p7)
    (hw_lim : nr * s ^ es * t ^ et * p6 ^ e6 * p7 ^ e7 < W_LIM)
    (hab : 2 * (nr * s ^ es * t ^ et * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) <
      sr * powSum s es * powSum t et * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hsigr : sigma 1 nr = sr)
    (hprim : ∀ d ∈ (nr * s ^ es * t ^ et * p6 ^ e6 * p7 ^ e7 * p8 ^ e8).properDivisors, d.Deficient)
    (hcov : PrimeCover (max 29 (t + 1)) 149 ps) (hp6_ge29 : 29 ≤ p6) :
    ∀ (fuel e : ℕ), 1 ≤ e → e ≤ es →
      loopEsDw s t nr sr ps fuel (s ^ e) (powSum s e) = true →
      200 ≤ 2 * (nr * s ^ es * t ^ et * p6 ^ e6 * p7 ^ e7) -
        sr * powSum s es * powSum t et * powSum p6 e6 * powSum p7 e7
  | 0, _, _, _, hchk => by simp [loopEsDw] at hchk
  | fuel + 1, e, he1, hees, hchk => by
    simp only [loopEsDw] at hchk
    split_ifs at hchk with hlim hdef
    · exfalso
      have h1 := Nat.pow_le_pow_right hs.pos hees
      have h2 : t ≤ t ^ et := Nat.le_self_pow (by omega) t
      have h3 : t + 2 ≤ p6 ^ e6 := le_trans htp6 (Nat.le_self_pow (by omega) p6)
      have h4 : t + 4 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (by omega) p7)
      have hle : nr * s ^ e * t * (t + 2) * (t + 4) ≤ nr * s ^ es * t ^ et * p6 ^ e6 * p7 ^ e7 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left nr h1) h2) h3) h4
      omega
    · exfalso
      set d := nr * s ^ e
      have hd_dvd : d ∣ nr * s ^ es * t ^ et * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 :=
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (mul_dvd_mul_left nr (Nat.pow_dvd_pow s hees)) _) _) _) _
      have hd_lt : d < nr * s ^ es * t ^ et * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 := by
        have hrem1 : 1 < t ^ et * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 :=
          mul_one_lt_right (mul_one_lt_right (mul_one_lt_right (one_lt_pow₀ ht.one_lt (by omega))
            (pow_pos hp6.pos e6)) (pow_pos hp7.pos e7)) (pow_pos hp8.pos e8)
        have h1 := fixed_dvd_lt (Nat.mul_pos hnr (pow_pos hs.pos es))
          hrem1 (Nat.mul_le_mul_left nr (Nat.pow_le_pow_right hs.pos hees))
        dsimp only [d]
        linarith only [h1, show nr * s ^ es * (t ^ et * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) =
          nr * s ^ es * t ^ et * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 by ring]
      have hd := deficient_sigma_lt (hprim d (Nat.mem_properDivisors.mpr ⟨hd_dvd, hd_lt⟩))
      have hsig_d : sigma 1 d = sr * powSum s e := by
        dsimp [d]; rw [sigma_mul_coprime (hcop_rs.pow_right e), hsigr, ← powSum_eq_sigma hs]
      rw [hsig_d] at hd; omega
    · simp only [Bool.and_eq_true] at hchk
      by_cases he_eq : e = es
      · subst he_eq
        have hc1' : loopEtDw t (nr * s ^ e) (sr * powSum s e) ps 30 (t ^ 1) (powSum t 1) = true := by
          simpa only [pow_one, powSum, one_mul] using hchk.1
        have hsigs : sigma 1 (nr * s ^ e) = sr * powSum s e := by
          rw [sigma_mul_coprime (hcop_rs.pow_right e), hsigr, ← powSum_eq_sigma hs]
        exact loopEtDw_sound ht hp6 hp7 hp8 het he6 he7 he8 (Nat.mul_pos hnr (pow_pos hs.pos e))
          htp6 hp67 hp78 hcop_st hcop_t6 hcop_67 hw_lim hab hsigs hprim hcov hp6_ge29 30 1 le_rfl het hc1'
      · have hchk' : loopEsDw s t nr sr ps fuel (s ^ (e + 1)) (powSum s (e + 1)) = true := by
          rw [pow_succ, powSum]; exact hchk.2
        exact loopEsDw_sound hs ht hp6 hp7 hp8 hes het he6 he7 he8 hnr htp6 hp67 hp78
          hcop_rs hcop_st hcop_t6 hcop_67 hw_lim hab hsigr hprim hcov hp6_ge29 fuel (e + 1) (by omega) (by omega) hchk'

lemma loopErDw_sound {r s t n13 s13 er es et p6 e6 p7 e7 p8 e8 : ℕ} {ps : List ℕ}
    (hr : r.Prime) (hs : s.Prime) (ht : t.Prime) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (her : 1 ≤ er) (hes : 1 ≤ es) (het : 1 ≤ et) (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hn13 : 0 < n13) (htp6 : t + 2 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (hcop_13r : Nat.Coprime n13 r) (hcop_rs : Nat.Coprime (n13 * r ^ er) s)
    (hcop_st : Nat.Coprime (n13 * r ^ er * s ^ es) t)
    (hcop_t6 : Nat.Coprime (n13 * r ^ er * s ^ es * t ^ et) p6)
    (hcop_67 : Nat.Coprime (n13 * r ^ er * s ^ es * t ^ et * p6 ^ e6) p7)
    (hw_lim : n13 * r ^ er * s ^ es * t ^ et * p6 ^ e6 * p7 ^ e7 < W_LIM)
    (hab : 2 * (n13 * r ^ er * s ^ es * t ^ et * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) <
      s13 * powSum r er * powSum s es * powSum t et * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hsig13 : sigma 1 n13 = s13)
    (hprim : ∀ d ∈ (n13 * r ^ er * s ^ es * t ^ et * p6 ^ e6 * p7 ^ e7 * p8 ^ e8).properDivisors, d.Deficient)
    (hcov : PrimeCover (max 29 (t + 1)) 149 ps) (hp6_ge29 : 29 ≤ p6) :
    ∀ (fuel e : ℕ), 1 ≤ e → e ≤ er →
      loopErDw r s t n13 s13 ps fuel (r ^ e) (powSum r e) = true →
      200 ≤ 2 * (n13 * r ^ er * s ^ es * t ^ et * p6 ^ e6 * p7 ^ e7) -
        s13 * powSum r er * powSum s es * powSum t et * powSum p6 e6 * powSum p7 e7
  | 0, _, _, _, hchk => by simp [loopErDw] at hchk
  | fuel + 1, e, he1, heer, hchk => by
    simp only [loopErDw] at hchk
    split_ifs at hchk with hlim hdef
    · exfalso
      have h1 := Nat.pow_le_pow_right hr.pos heer
      have h2 : s ≤ s ^ es := Nat.le_self_pow (by omega) s
      have h3 : t ≤ t ^ et := Nat.le_self_pow (by omega) t
      have h4 : t + 2 ≤ p6 ^ e6 := le_trans htp6 (Nat.le_self_pow (by omega) p6)
      have h5 : t + 4 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (by omega) p7)
      have hle : n13 * r ^ e * s * t * (t + 2) * (t + 4) ≤
          n13 * r ^ er * s ^ es * t ^ et * p6 ^ e6 * p7 ^ e7 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left n13 h1) h2) h3) h4) h5
      omega
    · exfalso
      set d := n13 * r ^ e
      have hd_dvd : d ∣ n13 * r ^ er * s ^ es * t ^ et * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 :=
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (mul_dvd_mul_left n13 (Nat.pow_dvd_pow r heer)) _) _) _) _) _
      have hd_lt : d < n13 * r ^ er * s ^ es * t ^ et * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 := by
        have hrem1 : 1 < s ^ es * t ^ et * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 :=
          mul_one_lt_right (mul_one_lt_right (mul_one_lt_right (mul_one_lt_right (one_lt_pow₀ hs.one_lt (by omega))
            (pow_pos ht.pos et)) (pow_pos hp6.pos e6)) (pow_pos hp7.pos e7)) (pow_pos hp8.pos e8)
        have h1 := fixed_dvd_lt (Nat.mul_pos hn13 (pow_pos hr.pos er))
          hrem1 (Nat.mul_le_mul_left n13 (Nat.pow_le_pow_right hr.pos heer))
        dsimp only [d]
        linarith only [h1, show n13 * r ^ er * (s ^ es * t ^ et * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) =
          n13 * r ^ er * s ^ es * t ^ et * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 by ring]
      have hd := deficient_sigma_lt (hprim d (Nat.mem_properDivisors.mpr ⟨hd_dvd, hd_lt⟩))
      have hsig_d : sigma 1 d = s13 * powSum r e := by
        dsimp [d]; rw [sigma_mul_coprime (hcop_13r.pow_right e), hsig13, ← powSum_eq_sigma hr]
      rw [hsig_d] at hd; omega
    · simp only [Bool.and_eq_true] at hchk
      by_cases he_eq : e = er
      · subst he_eq
        have hc1' : loopEsDw s t (n13 * r ^ e) (s13 * powSum r e) ps 30 (s ^ 1) (powSum s 1) = true := by
          simpa only [pow_one, powSum, one_mul] using hchk.1
        have hsigr : sigma 1 (n13 * r ^ e) = s13 * powSum r e := by
          rw [sigma_mul_coprime (hcop_13r.pow_right e), hsig13, ← powSum_eq_sigma hr]
        exact loopEsDw_sound hs ht hp6 hp7 hp8 hes het he6 he7 he8 (Nat.mul_pos hn13 (pow_pos hr.pos e))
          htp6 hp67 hp78 hcop_rs hcop_st hcop_t6 hcop_67 hw_lim hab hsigr hprim hcov hp6_ge29 30 1 le_rfl hes hc1'
      · have hchk' : loopErDw r s t n13 s13 ps fuel (r ^ (e + 1)) (powSum r (e + 1)) = true := by
          rw [pow_succ, powSum]; exact hchk.2
        exact loopErDw_sound hr hs ht hp6 hp7 hp8 her hes het he6 he7 he8 hn13 htp6 hp67 hp78
          hcop_13r hcop_rs hcop_st hcop_t6 hcop_67 hw_lim hab hsig13 hprim hcov hp6_ge29 fuel (e + 1) (by omega) (by omega) hchk'

lemma loopE13Dw_sound {r s t e3 e13 er es et p6 e6 p7 e7 p8 e8 : ℕ} {ps : List ℕ}
    (hr : r.Prime) (hs : s.Prime) (ht : t.Prime) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (he13 : 1 ≤ e13) (her : 1 ≤ er) (hes : 1 ≤ es) (het : 1 ≤ et) (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (htp6 : t + 2 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (hsex : e3 = 2 ∨ (e3 = 3 ∧ e13 = 1) → s = 19)
    (hcop_13r : Nat.Coprime (3 ^ e3 * 13 ^ e13) r)
    (hcop_rs : Nat.Coprime (3 ^ e3 * 13 ^ e13 * r ^ er) s)
    (hcop_st : Nat.Coprime (3 ^ e3 * 13 ^ e13 * r ^ er * s ^ es) t)
    (hcop_t6 : Nat.Coprime (3 ^ e3 * 13 ^ e13 * r ^ er * s ^ es * t ^ et) p6)
    (hcop_67 : Nat.Coprime (3 ^ e3 * 13 ^ e13 * r ^ er * s ^ es * t ^ et * p6 ^ e6) p7)
    (hw_lim : 3 ^ e3 * 13 ^ e13 * r ^ er * s ^ es * t ^ et * p6 ^ e6 * p7 ^ e7 < W_LIM)
    (hab : 2 * (3 ^ e3 * 13 ^ e13 * r ^ er * s ^ es * t ^ et * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) <
      powSum 3 e3 * powSum 13 e13 * powSum r er * powSum s es * powSum t et * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hprim : ∀ d ∈ (3 ^ e3 * 13 ^ e13 * r ^ er * s ^ es * t ^ et * p6 ^ e6 * p7 ^ e7 * p8 ^ e8).properDivisors, d.Deficient)
    (hcov : PrimeCover (max 29 (t + 1)) 149 ps) (hp6_ge29 : 29 ≤ p6) :
    ∀ (fuel e : ℕ), 1 ≤ e → e ≤ e13 → e13 < e + fuel →
      loopE13Dw r s t e3 (3 ^ e3) (powSum 3 e3) ps fuel e (13 ^ e) (powSum 13 e) = true →
      200 ≤ 2 * (3 ^ e3 * 13 ^ e13 * r ^ er * s ^ es * t ^ et * p6 ^ e6 * p7 ^ e7) -
        powSum 3 e3 * powSum 13 e13 * powSum r er * powSum s es * powSum t et * powSum p6 e6 * powSum p7 e7
  | 0, _, _, hee13, hfuel, _ => by omega
  | fuel + 1, e, he1, hee13, hfuel, hchk => by
    have h13p : Nat.Prime 13 := by decide
    simp only [loopE13Dw] at hchk
    by_cases hlim : 3 ^ e3 * 13 ^ e * r * s * t * (t + 2) * (t + 4) ≥ W_LIM
    · exfalso
      have h1 := Nat.pow_le_pow_right (by omega : 0 < 13) hee13
      have h2 : r ≤ r ^ er := Nat.le_self_pow (by omega) r
      have h3 : s ≤ s ^ es := Nat.le_self_pow (by omega) s
      have h4 : t ≤ t ^ et := Nat.le_self_pow (by omega) t
      have h5 : t + 2 ≤ p6 ^ e6 := le_trans htp6 (Nat.le_self_pow (by omega) p6)
      have h6 : t + 4 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (by omega) p7)
      have hle : 3 ^ e3 * 13 ^ e * r * s * t * (t + 2) * (t + 4) ≤
          3 ^ e3 * 13 ^ e13 * r ^ er * s ^ es * t ^ et * p6 ^ e6 * p7 ^ e7 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul (Nat.mul_le_mul_left (3 ^ e3) h1) h2) h3) h4) h5) h6
      omega
    · simp only [hlim, ↓reduceIte] at hchk
      by_cases hdef : powSum 3 e3 * powSum 13 e ≥ 2 * (3 ^ e3 * 13 ^ e)
      · exfalso
        set d := 3 ^ e3 * 13 ^ e
        have hd_dvd : d ∣ 3 ^ e3 * 13 ^ e13 * r ^ er * s ^ es * t ^ et * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 :=
          dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (mul_dvd_mul_left (3 ^ e3) (Nat.pow_dvd_pow 13 hee13)) _) _) _) _) _) _
        have hd_lt : d < 3 ^ e3 * 13 ^ e13 * r ^ er * s ^ es * t ^ et * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 := by
          have hrem1 : 1 < r ^ er * s ^ es * t ^ et * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 :=
            mul_one_lt_right (mul_one_lt_right (mul_one_lt_right (mul_one_lt_right (mul_one_lt_right
              (one_lt_pow₀ hr.one_lt (by omega)) (pow_pos hs.pos es)) (pow_pos ht.pos et))
              (pow_pos hp6.pos e6)) (pow_pos hp7.pos e7)) (pow_pos hp8.pos e8)
          have h1 := fixed_dvd_lt (Nat.mul_pos (pow_pos (by omega : 0 < 3) e3) (pow_pos (by omega : 0 < 13) e13)) hrem1
            (Nat.mul_le_mul_left (3 ^ e3) (Nat.pow_le_pow_right (by omega : 0 < 13) hee13))
          dsimp only [d]
          linarith only [h1, show 3 ^ e3 * 13 ^ e13 * (r ^ er * s ^ es * t ^ et * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) =
            3 ^ e3 * 13 ^ e13 * r ^ er * s ^ es * t ^ et * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 by ring]
        have hd := deficient_sigma_lt (hprim d (Nat.mem_properDivisors.mpr ⟨hd_dvd, hd_lt⟩))
        have hcop3_13 : Nat.Coprime (3 ^ e3) (13 ^ e) := coprime_pow_of_lt Nat.prime_three h13p (by omega)
        have hsig_d : sigma 1 d = powSum 3 e3 * powSum 13 e := by
          dsimp [d]; rw [sigma_mul_coprime hcop3_13, ← powSum_eq_sigma Nat.prime_three, ← powSum_eq_sigma h13p]
        rw [hsig_d] at hd; omega
      · simp only [hdef, ↓reduceIte, Bool.and_eq_true] at hchk
        by_cases he_eq : e = e13
        · subst he_eq
          have hnoskip : ((e3 == 2 || (e3 == 3 && e == 1)) && decide (s != 19)) = false := by
            simp only [Bool.and_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne,
              decide_eq_false_iff_not, bne_iff_ne, not_not]
            by_cases hc : e3 = 2 ∨ (e3 = 3 ∧ e = 1)
            · exact Or.inr (hsex hc)
            · push Not at hc
              left
              refine ⟨hc.1, ?_⟩
              by_cases h3 : e3 = 3
              · exact Or.inr (hc.2 h3)
              · exact Or.inl h3
          have hnoskip' : ¬ ((e3 == 2 || (e3 == 3 && e == 1)) = true ∧ decide (s != 19) = true) := by
            rw [← Bool.and_eq_true, hnoskip]; decide
          have hc1 := hchk.1
          simp only [hnoskip', ↓reduceIte] at hc1
          have hc1' : loopErDw r s t (3 ^ e3 * 13 ^ e) (powSum 3 e3 * powSum 13 e) ps 30 (r ^ 1) (powSum r 1) = true := by
            simpa only [pow_one, powSum, one_mul] using hc1
          have hcop3_13 : Nat.Coprime (3 ^ e3) (13 ^ e) := coprime_pow_of_lt Nat.prime_three h13p (by omega)
          have hsig13 : sigma 1 (3 ^ e3 * 13 ^ e) = powSum 3 e3 * powSum 13 e := by
            rw [sigma_mul_coprime hcop3_13, ← powSum_eq_sigma Nat.prime_three, ← powSum_eq_sigma h13p]
          exact loopErDw_sound hr hs ht hp6 hp7 hp8 her hes het he6 he7 he8
            (Nat.mul_pos (pow_pos (by omega) e3) (pow_pos (by omega) e)) htp6 hp67 hp78
            hcop_13r hcop_rs hcop_st hcop_t6 hcop_67 hw_lim hab hsig13 hprim hcov hp6_ge29 30 1 le_rfl her hc1'
        · have hchk' : loopE13Dw r s t e3 (3 ^ e3) (powSum 3 e3) ps fuel (e + 1) (13 ^ (e + 1)) (powSum 13 (e + 1)) = true := by
            rw [pow_succ, powSum]; exact hchk.2
          exact loopE13Dw_sound hr hs ht hp6 hp7 hp8 he13 her hes het he6 he7 he8
            htp6 hp67 hp78 hsex hcop_13r hcop_rs hcop_st hcop_t6 hcop_67
            hw_lim hab hprim hcov hp6_ge29 fuel (e + 1) (by omega) (by omega) (by omega) hchk'

lemma loopE3Dw_sound {r s t e3 e13 er es et p6 e6 p7 e7 p8 e8 : ℕ} {ps : List ℕ}
    (hr : r.Prime) (hs : s.Prime) (ht : t.Prime) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (he13 : 1 ≤ e13) (he13_le : e13 ≤ 10)
    (her : 1 ≤ er) (hes : 1 ≤ es) (het : 1 ≤ et) (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (htp6 : t + 2 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (hsex : e3 = 2 ∨ (e3 = 3 ∧ e13 = 1) → s = 19)
    (hcop_13r : Nat.Coprime (3 ^ e3 * 13 ^ e13) r)
    (hcop_rs : Nat.Coprime (3 ^ e3 * 13 ^ e13 * r ^ er) s)
    (hcop_st : Nat.Coprime (3 ^ e3 * 13 ^ e13 * r ^ er * s ^ es) t)
    (hcop_t6 : Nat.Coprime (3 ^ e3 * 13 ^ e13 * r ^ er * s ^ es * t ^ et) p6)
    (hcop_67 : Nat.Coprime (3 ^ e3 * 13 ^ e13 * r ^ er * s ^ es * t ^ et * p6 ^ e6) p7)
    (hw_lim : 3 ^ e3 * 13 ^ e13 * r ^ er * s ^ es * t ^ et * p6 ^ e6 * p7 ^ e7 < W_LIM)
    (hab : 2 * (3 ^ e3 * 13 ^ e13 * r ^ er * s ^ es * t ^ et * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) <
      powSum 3 e3 * powSum 13 e13 * powSum r er * powSum s es * powSum t et * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hprim : ∀ d ∈ (3 ^ e3 * 13 ^ e13 * r ^ er * s ^ es * t ^ et * p6 ^ e6 * p7 ^ e7 * p8 ^ e8).properDivisors, d.Deficient)
    (hcov : PrimeCover (max 29 (t + 1)) 149 ps) (hp6_ge29 : 29 ≤ p6) :
    ∀ (fuel e : ℕ), e ≤ e3 → e3 < e + fuel →
      loopE3Dw r s t ps fuel e (3 ^ e) (powSum 3 e) = true →
      200 ≤ 2 * (3 ^ e3 * 13 ^ e13 * r ^ er * s ^ es * t ^ et * p6 ^ e6 * p7 ^ e7) -
        powSum 3 e3 * powSum 13 e13 * powSum r er * powSum s es * powSum t et * powSum p6 e6 * powSum p7 e7
  | 0, _, hee3, hfuel, _ => by omega
  | fuel + 1, e, hee3, hfuel, hchk => by
    simp only [loopE3Dw] at hchk
    split_ifs at hchk with hlim
    · exfalso
      have h1 := Nat.pow_le_pow_right (by omega : 0 < 3) hee3
      have h2 : 13 ≤ 13 ^ e13 := Nat.le_self_pow (by omega) 13
      have h3 : r ≤ r ^ er := Nat.le_self_pow (by omega) r
      have h4 : s ≤ s ^ es := Nat.le_self_pow (by omega) s
      have h5 : t ≤ t ^ et := Nat.le_self_pow (by omega) t
      have h6 : t + 2 ≤ p6 ^ e6 := le_trans htp6 (Nat.le_self_pow (by omega) p6)
      have h7 : t + 4 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (by omega) p7)
      have hle : 3 ^ e * 13 * r * s * t * (t + 2) * (t + 4) ≤
          3 ^ e3 * 13 ^ e13 * r ^ er * s ^ es * t ^ et * p6 ^ e6 * p7 ^ e7 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4) h5) h6) h7
      omega
    · simp only [Bool.and_eq_true] at hchk
      by_cases he_eq : e = e3
      · subst he_eq
        have hc1' : loopE13Dw r s t e (3 ^ e) (powSum 3 e) ps 10 1 (13 ^ 1) (powSum 13 1) = true := by
          simpa only [pow_one, powSum] using hchk.1
        exact loopE13Dw_sound hr hs ht hp6 hp7 hp8 he13 her hes het he6 he7 he8
          htp6 hp67 hp78 hsex hcop_13r hcop_rs hcop_st hcop_t6 hcop_67
          hw_lim hab hprim hcov hp6_ge29 10 1 le_rfl he13 (by omega) hc1'
      · have hchk' : loopE3Dw r s t ps fuel (e + 1) (3 ^ (e + 1)) (powSum 3 (e + 1)) = true := by
          rw [pow_succ, powSum]; exact hchk.2
        exact loopE3Dw_sound hr hs ht hp6 hp7 hp8 he13 he13_le her hes het he6 he7 he8
          htp6 hp67 hp78 hsex hcop_13r hcop_rs hcop_st hcop_t6 hcop_67
          hw_lim hab hprim hcov hp6_ge29 fuel (e + 1) (by omega) (by omega) hchk'

/- ## Section 5: Unified triple solver and `main` -/

lemma lift_m5_step {D BF : Finset ℕ} {m5 K p U MB : ℕ}
    (hp : p.Prime) (hK : 0 < K)
    (hD_dvd : ∀ d ∈ D, d ∣ m5 * K ∧ d < m5 * K)
    (hB_dvd : ∀ b ∈ BF, b ∣ m5 ∧ b < m5 ∧ ¬ p ∣ b)
    (hcovD : Covered D C_COV U)
    (hmodB : ∀ r < p, ∃ t ⊆ BF, (∑ b ∈ t, b) ≤ MB ∧ (∑ b ∈ t, b) % p = r)
    (hstep : p * C_COV + MB ≤ U + 1) (k : ℕ) :
    ∃ E : Finset ℕ,
      (∀ d ∈ E, d ∣ m5 * (K * p ^ k) ∧ d < m5 * (K * p ^ k)) ∧
      Covered E C_COV (p ^ k * U) := by
  have hB_dvd' : ∀ b ∈ BF, b ∣ m5 * K ∧ b < m5 * K ∧ ¬ p ∣ b := by
    intro b hb
    obtain ⟨h1, h2, h3⟩ := hB_dvd b hb
    exact ⟨dvd_mul_of_dvd_left h1 K, lt_of_lt_of_le h2 (Nat.le_mul_of_pos_right m5 hK), h3⟩
  obtain ⟨E, hE_dvd, hcovE⟩ := covered_lift_pow hp hD_dvd hB_dvd' hcovD hmodB hstep k
  refine ⟨E, ?_, hcovE⟩
  intro d hd
  have := hE_dvd d hd
  rwa [mul_assoc] at this

lemma solve_triple
    {n r s t p6 p7 p8 e3 e13 er es et e6 e7 e8 : ℕ}
    {base rest b3 b13 br bs bt : List ℕ}
    (hr : r.Prime) (hs : s.Prime) (ht : t.Prime) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (h13r : 13 < r) (hrs : r < s) (hst : s < t) (ht23 : 23 ≤ t) (htp6 : t + 2 ≤ p6)
    (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8) (hp6_ge29 : 29 ≤ p6)
    (hp6_lt : p6 < 61) (hp7_lt : p7 < 149)
    (h_rst : (r = 17 ∧ s = 19) ∨ (r = 17 ∧ s = 23) ∨ (r = 19 ∧ s = 23))
    (ht_le : t ≤ 37)
    (he3_lo : 2 ≤ e3) (he3_hi : e3 ≤ 24) (hrex : r = 19 → 4 ≤ e3)
    (he13_lo : 1 ≤ e13) (he13_hi : e13 ≤ 10)
    (her : 1 ≤ er) (hes : 1 ≤ es) (het : 1 ≤ et) (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hsex : e3 = 2 ∨ (e3 = 3 ∧ e13 = 1) → s = 19)
    (hn_eq : n = 3 ^ e3 * 13 ^ e13 * r ^ er * s ^ es * t ^ et * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (hsize : n < LIMIT) (hab_n : n.Abundant)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hcov_ok : checkTripleCov r s t base rest b3 b13 br bs bt = true)
    (hse_ok : checkTripleSmallE r s t = true)
    (hdw_ok : checkTripleDw r s t = true) :
    n.Pseudoperfect := by
  have h13p : Nat.Prime 13 := by decide
  set w := 3 ^ e3 * 13 ^ e13 * r ^ er * s ^ es * t ^ et * p6 ^ e6 * p7 ^ e7
  set sw := powSum 3 e3 * powSum 13 e13 * powSum r er * powSum s es * powSum t et * powSum p6 e6 * powSum p7 e7
  set m5 := 9 * 13 * r * s * t
  have hcop3_13 : Nat.Coprime (3 ^ e3) (13 ^ e13) := coprime_pow_of_lt Nat.prime_three h13p (by omega)
  have hcop_13r : Nat.Coprime (3 ^ e3 * 13 ^ e13) r :=
    (coprime_pow_prime_of_lt Nat.prime_three hr (by omega)).mul_left (coprime_pow_prime_of_lt h13p hr h13r)
  have hcop_rs : Nat.Coprime (3 ^ e3 * 13 ^ e13 * r ^ er) s :=
    ((coprime_pow_prime_of_lt Nat.prime_three hs (by omega)).mul_left (coprime_pow_prime_of_lt h13p hs (by omega))).mul_left
      (coprime_pow_prime_of_lt hr hs hrs)
  have hcop_st : Nat.Coprime (3 ^ e3 * 13 ^ e13 * r ^ er * s ^ es) t :=
    (((coprime_pow_prime_of_lt Nat.prime_three ht (by omega)).mul_left (coprime_pow_prime_of_lt h13p ht (by omega))).mul_left
      (coprime_pow_prime_of_lt hr ht (by omega))).mul_left (coprime_pow_prime_of_lt hs ht hst)
  have hcop_t6 : Nat.Coprime (3 ^ e3 * 13 ^ e13 * r ^ er * s ^ es * t ^ et) p6 :=
    ((((coprime_pow_prime_of_lt Nat.prime_three hp6 (by omega)).mul_left (coprime_pow_prime_of_lt h13p hp6 (by omega))).mul_left
      (coprime_pow_prime_of_lt hr hp6 (by omega))).mul_left (coprime_pow_prime_of_lt hs hp6 (by omega))).mul_left
      (coprime_pow_prime_of_lt ht hp6 (by omega))
  have hcop_67 : Nat.Coprime (3 ^ e3 * 13 ^ e13 * r ^ er * s ^ es * t ^ et * p6 ^ e6) p7 :=
    (((((coprime_pow_prime_of_lt Nat.prime_three hp7 (by omega)).mul_left (coprime_pow_prime_of_lt h13p hp7 (by omega))).mul_left
      (coprime_pow_prime_of_lt hr hp7 (by omega))).mul_left (coprime_pow_prime_of_lt hs hp7 (by omega))).mul_left
      (coprime_pow_prime_of_lt ht hp7 (by omega))).mul_left (coprime_pow_prime_of_lt hp6 hp7 (by omega))
  have hcop_w8 : Nat.Coprime w p8 :=
    ((((((coprime_pow_prime_of_lt Nat.prime_three hp8 (by omega)).mul_left (coprime_pow_prime_of_lt h13p hp8 (by omega))).mul_left
      (coprime_pow_prime_of_lt hr hp8 (by omega))).mul_left (coprime_pow_prime_of_lt hs hp8 (by omega))).mul_left
      (coprime_pow_prime_of_lt ht hp8 (by omega))).mul_left (coprime_pow_prime_of_lt hp6 hp8 (by omega))).mul_left
      (coprime_pow_prime_of_lt hp7 hp8 (by omega))
  have hsig_w : sigma 1 w = sw := by
    dsimp [w, sw]
    rw [sigma_mul_coprime (hcop_67.pow_right e7), sigma_mul_coprime (hcop_t6.pow_right e6),
        sigma_mul_coprime (hcop_st.pow_right et), sigma_mul_coprime (hcop_rs.pow_right es),
        sigma_mul_coprime (hcop_13r.pow_right er), sigma_mul_coprime hcop3_13,
        ← powSum_eq_sigma Nat.prime_three, ← powSum_eq_sigma h13p, ← powSum_eq_sigma hr,
        ← powSum_eq_sigma hs, ← powSum_eq_sigma ht, ← powSum_eq_sigma hp6, ← powSum_eq_sigma hp7]
  have hsig_n : sigma 1 n = sw * powSum p8 e8 := by
    rw [hn_eq]
    rw [sigma_mul_coprime (hcop_w8.pow_right e8), hsig_w, ← powSum_eq_sigma hp8]
  have hab_raw : 2 * n < sigma 1 n := by
    rw [sigma_one_apply]; exact Nat.abundant_iff_sum_divisors.mp hab_n
  have hab_w : 2 * (w * p8 ^ e8) < sw * powSum p8 e8 := by
    rw [← hn_eq, ← hsig_n]; exact hab_raw
  have hw_pos : 0 < w := by
    dsimp [w]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
      (pow_pos (by omega) e3) (pow_pos (by omega) e13)) (pow_pos hr.pos er))
      (pow_pos hs.pos es)) (pow_pos ht.pos et)) (pow_pos hp6.pos e6)) (pow_pos hp7.pos e7)
  have hm5_dvd_w : m5 ∣ w := by
    have h3 : 9 ∣ 3 ^ e3 := by
      have : 9 = 3 ^ 2 := by decide
      rw [this]; exact Nat.pow_dvd_pow 3 he3_lo
    have h13 : 13 ∣ 13 ^ e13 := dvd_pow_self 13 (by omega)
    have hrr : r ∣ r ^ er := dvd_pow_self r (by omega)
    have hss : s ∣ s ^ es := dvd_pow_self s (by omega)
    have htt : t ∣ t ^ et := dvd_pow_self t (by omega)
    dsimp [m5, w]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul h3 h13) hrr) hss) htt) _) _
  have hm5_dvd_n : m5 ∣ n := by rw [hn_eq]; exact dvd_mul_of_dvd_left hm5_dvd_w _
  have hm5_lt_n : m5 < n := by
    have hle : m5 ≤ w := Nat.le_of_dvd hw_pos hm5_dvd_w
    have hp1 : 1 < p8 ^ e8 := one_lt_pow₀ hp8.one_lt (by omega)
    rw [hn_eq]; exact fixed_dvd_lt hw_pos hp1 hle
  -- Unpack checkTripleCov
  simp only [checkTripleCov, Bool.and_eq_true] at hcov_ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hcspec, hmb3⟩, hmb13⟩, hmbr⟩, hmbs⟩, hmbt⟩, hsm13⟩, hsm9⟩, hsm23⟩ := hcov_ok
  obtain ⟨D0, U0, hD0_dvd, hU0_700, hU0_7m, hcov0, hbase_nd, hbase_dvd⟩ := checkCovSpec_sound hcspec
  -- Handle small excess E < 51 via modular kill OR checkTripleSmallE
  set E := sigma 1 n - 2 * n
  have hE_pos : 0 < E := by omega
  by_cases hE_small : E < C_COV
  · by_cases hmk : modKill r s t sw = true
    · -- A divisor g divides both sigma 1 w (hence sigma 1 n) and n, hence divides E; base covers E!
      have hbase_sub : base.toFinset ⊆ n.properDivisors := by
        intro d hd
        obtain ⟨hd1, hd2⟩ := hbase_dvd d (List.mem_toFinset.mp hd)
        exact Nat.mem_properDivisors.mpr ⟨hd1.trans hm5_dvd_n, lt_trans hd2 hm5_lt_n⟩
      have hdvd_E_of : ∀ g, g ∣ sw → g ∣ n → g ∣ E := by
        intro g hgsw hgn
        have hgsn : g ∣ sigma 1 n := by rw [hsig_n]; exact dvd_mul_of_dvd_left hgsw _
        have hg2n : g ∣ 2 * n := dvd_mul_of_dvd_right hgn 2
        exact Nat.dvd_sub hgsn hg2n
      simp only [modKill, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hmk
      rcases hmk with (((h13 | ⟨hr17, h9 | h17⟩) | ⟨hr19, h27⟩) | ⟨hst23, h23⟩)
      · have hg : 13 ∣ E := hdvd_E_of 13 (Nat.dvd_of_mod_eq_zero h13)
          (dvd_trans ⟨9 * r * s * t, by dsimp [m5]; ring⟩ hm5_dvd_n)
        obtain ⟨T, hT, hTsum⟩ := checkSmallMults_sound hbase_nd hsm13 hE_pos hE_small hg
        exact pseudoperfect_of_excess_subset hab_n (hT.trans hbase_sub) hTsum
      · simp only [hr17, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true] at hsm9
        have hg : 9 ∣ E := hdvd_E_of 9 (Nat.dvd_of_mod_eq_zero h9)
          (dvd_trans ⟨13 * r * s * t, by dsimp [m5]; ring⟩ hm5_dvd_n)
        obtain ⟨T, hT, hTsum⟩ := checkSmallMults_sound hbase_nd hsm9.1 hE_pos hE_small hg
        exact pseudoperfect_of_excess_subset hab_n (hT.trans hbase_sub) hTsum
      · simp only [hr17, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true] at hsm9
        have hg : 17 ∣ E := hdvd_E_of 17 (Nat.dvd_of_mod_eq_zero h17)
          (dvd_trans ⟨9 * 13 * s * t, by dsimp [m5]; rw [hr17]; ring⟩ hm5_dvd_n)
        obtain ⟨T, hT, hTsum⟩ := checkSmallMults_sound hbase_nd hsm9.2 hE_pos hE_small hg
        exact pseudoperfect_of_excess_subset hab_n (hT.trans hbase_sub) hTsum
      · have hne17 : (r == 17) = false := by rw [hr19]; decide
        simp only [hne17, Bool.false_eq_true, ↓reduceIte] at hsm9
        have he3_4 : 4 ≤ e3 := hrex hr19
        have h27n : 27 ∣ n := by
          have h27 : 27 ∣ 3 ^ e3 := by
            have : 27 = 3 ^ 3 := by decide
            rw [this]; exact Nat.pow_dvd_pow 3 (by omega)
          rw [hn_eq]
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h27 _) _) _) _) _) _) _
        have hg : 27 ∣ E := hdvd_E_of 27 (Nat.dvd_of_mod_eq_zero h27) h27n
        obtain ⟨T, hT, hTsum⟩ := checkSmallMults_sound hbase_nd hsm9 hE_pos hE_small hg
        exact pseudoperfect_of_excess_subset hab_n (hT.trans hbase_sub) hTsum
      · have h23_cond : (s == 23 || t == 23) = true := by
          simp only [Bool.or_eq_true, beq_iff_eq]; exact hst23
        simp only [h23_cond, ↓reduceIte] at hsm23
        have h23n : 23 ∣ n := by
          rcases hst23 with hs23 | ht23'
          · exact dvd_trans ⟨9 * 13 * r * t, by dsimp [m5]; rw [hs23]; ring⟩ hm5_dvd_n
          · exact dvd_trans ⟨9 * 13 * r * s, by dsimp [m5]; rw [ht23']; ring⟩ hm5_dvd_n
        have hg : 23 ∣ E := hdvd_E_of 23 (Nat.dvd_of_mod_eq_zero h23) h23n
        obtain ⟨T, hT, hTsum⟩ := checkSmallMults_sound hbase_nd hsm23 hE_pos hE_small hg
        exact pseudoperfect_of_excess_subset hab_n (hT.trans hbase_sub) hTsum
    · -- No modular kill: `checkTripleSmallE` proves C_COV <= E, contradicting E < C_COV!
      exfalso
      have hnomod : modKill r s t sw = false := Bool.eq_false_iff.mpr hmk
      have hge51 : C_COV ≤ E := by
        dsimp [E]; rw [hsig_n, hn_eq]
        unfold checkTripleSmallE at hse_ok
        by_cases hr19 : r = 19
        · have hbeq : (r == 19) = true := beq_iff_eq.mpr hr19
          simp only [hbeq, ↓reduceIte] at hse_ok
          have he3_4 : 4 ≤ e3 := hrex hr19
          have h81 : (81 : ℕ) = 3 ^ 4 := by decide
          have h121 : (121 : ℕ) = powSum 3 4 := by decide
          rw [h81, h121] at hse_ok
          exact loopE3SmallE_sound hr hs ht hp6 hp7 hp8 he13_lo he13_hi her hes het he6 he7 he8
            ht23 htp6 hp67 hp78 hsex hcop_13r hcop_rs hcop_st hcop_t6 hcop_67 hcop_w8
            (by rwa [← hn_eq]) hab_w (by rwa [← hn_eq]) hnomod (primeCover_tailAfter ht23) hp6_ge29
            21 4 he3_4 (by omega) hse_ok
        · have hbeq : (r == 19) = false := beq_false_of_ne hr19
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hse_ok
          have h9 : (9 : ℕ) = 3 ^ 2 := by decide
          have h13 : (13 : ℕ) = powSum 3 2 := by decide
          rw [h9, h13] at hse_ok
          exact loopE3SmallE_sound hr hs ht hp6 hp7 hp8 he13_lo he13_hi her hes het he6 he7 he8
            ht23 htp6 hp67 hp78 hsex hcop_13r hcop_rs hcop_st hcop_t6 hcop_67 hcop_w8
            (by rwa [← hn_eq]) hab_w (by rwa [← hn_eq]) hnomod (primeCover_tailAfter ht23) hp6_ge29
            23 2 he3_lo (by omega) hse_ok
      omega
  · -- Main case: C_COV <= E! Lift D0 through all 8 prime powers to cover [C_COV, U_n] with E <= U_n!
    have hE_ge : C_COV ≤ E := by omega
    obtain ⟨BF3, hB3_dvd, hB3_mod⟩ := checkModCover_sound hmb3
    obtain ⟨BF13, hB13_dvd, hB13_mod⟩ := checkModCover_sound hmb13
    obtain ⟨BFr, hBr_dvd, hBr_mod⟩ := checkModCover_sound hmbr
    obtain ⟨BFs, hBs_dvd, hBs_mod⟩ := checkModCover_sound hmbs
    obtain ⟨BFt, hBt_dvd, hBt_mod⟩ := checkModCover_sound hmbt
    -- Step 1: lift D0 through 3^(e3-2), 13^(e13-1), r^(er-1), s^(es-1), t^(et-1)
    have hD0_dvd1 : ∀ d ∈ D0, d ∣ m5 * 1 ∧ d < m5 * 1 := by simpa using hD0_dvd
    obtain ⟨D1, hD1_dvd, hcov1⟩ := lift_m5_step Nat.prime_three (by omega : 0 < 1)
      hD0_dvd1 hB3_dvd hcov0 hB3_mod (by dsimp [C_COV]; omega) (e3 - 2)
    set K1 := 1 * 3 ^ (e3 - 2)
    have hK1_pos : 0 < K1 := by dsimp [K1]; exact Nat.mul_pos (by omega) (pow_pos (by omega) _)
    have hU1_ge : 700000 ≤ 3 ^ (e3 - 2) * U0 :=
      le_trans hU0_700 (Nat.le_mul_of_pos_left U0 (pow_pos (by omega) _))
    obtain ⟨D2, hD2_dvd, hcov2⟩ := lift_m5_step h13p hK1_pos
      hD1_dvd hB13_dvd hcov1 hB13_mod (by dsimp [C_COV]; omega) (e13 - 1)
    set K2 := K1 * 13 ^ (e13 - 1)
    have hK2_pos : 0 < K2 := Nat.mul_pos hK1_pos (pow_pos (by omega) _)
    have hU2_ge : 700000 ≤ 13 ^ (e13 - 1) * (3 ^ (e3 - 2) * U0) :=
      le_trans hU1_ge (Nat.le_mul_of_pos_left _ (pow_pos (by omega) _))
    obtain ⟨D3, hD3_dvd, hcov3⟩ := lift_m5_step hr hK2_pos
      hD2_dvd hBr_dvd hcov2 hBr_mod (by dsimp [C_COV]; omega) (er - 1)
    set K3 := K2 * r ^ (er - 1)
    have hK3_pos : 0 < K3 := Nat.mul_pos hK2_pos (pow_pos hr.pos _)
    have hU3_ge : 700000 ≤ r ^ (er - 1) * (13 ^ (e13 - 1) * (3 ^ (e3 - 2) * U0)) :=
      le_trans hU2_ge (Nat.le_mul_of_pos_left _ (pow_pos hr.pos _))
    obtain ⟨D4, hD4_dvd, hcov4⟩ := lift_m5_step hs hK3_pos
      hD3_dvd hBs_dvd hcov3 hBs_mod (by dsimp [C_COV]; omega) (es - 1)
    set K4 := K3 * s ^ (es - 1)
    have hK4_pos : 0 < K4 := Nat.mul_pos hK3_pos (pow_pos hs.pos _)
    have hU4_ge : 700000 ≤ s ^ (es - 1) * (r ^ (er - 1) * (13 ^ (e13 - 1) * (3 ^ (e3 - 2) * U0))) :=
      le_trans hU3_ge (Nat.le_mul_of_pos_left _ (pow_pos hs.pos _))
    obtain ⟨D5, hD5_dvd, hcov5⟩ := lift_m5_step ht hK4_pos
      hD4_dvd hBt_dvd hcov4 hBt_mod (by dsimp [C_COV]; omega) (et - 1)
    set K5 := K4 * t ^ (et - 1)
    set U5 := t ^ (et - 1) * (s ^ (es - 1) * (r ^ (er - 1) * (13 ^ (e13 - 1) * (3 ^ (e3 - 2) * U0))))
    have hU5_ge : 700000 ≤ U5 := le_trans hU4_ge (Nat.le_mul_of_pos_left _ (pow_pos ht.pos _))
    have h5_eq : m5 * K5 = 3 ^ e3 * 13 ^ e13 * r ^ er * s ^ es * t ^ et := by
      dsimp [m5, K5, K4, K3, K2, K1]
      have h3 : 9 * 3 ^ (e3 - 2) = 3 ^ e3 := by
        have : 9 = 3 ^ 2 := by decide
        rw [this, ← pow_add, Nat.add_sub_of_le he3_lo]
      have h13 : 13 * 13 ^ (e13 - 1) = 13 ^ e13 := by
        rw [mul_comm, ← pow_succ, Nat.sub_add_cancel he13_lo]
      have hrr : r * r ^ (er - 1) = r ^ er := by
        rw [mul_comm, ← pow_succ, Nat.sub_add_cancel her]
      have hss : s * s ^ (es - 1) = s ^ es := by
        rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hes]
      have htt : t * t ^ (et - 1) = t ^ et := by
        rw [mul_comm, ← pow_succ, Nat.sub_add_cancel het]
      calc 9 * 13 * r * s * t * (1 * 3 ^ (e3 - 2) * 13 ^ (e13 - 1) * r ^ (er - 1) * s ^ (es - 1) * t ^ (et - 1))
          = (9 * 3 ^ (e3 - 2)) * (13 * 13 ^ (e13 - 1)) * (r * r ^ (er - 1)) * (s * s ^ (es - 1)) * (t * t ^ (et - 1)) := by ring
        _ = 3 ^ e3 * 13 ^ e13 * r ^ er * s ^ es * t ^ et := by rw [h3, h13, hrr, hss, htt]
    have hU5_eq : U5 = K5 * U0 := by dsimp [U5, K5, K4, K3, K2, K1]; ring
    rw [h5_eq] at hD5_dvd
    -- Step 2: lift D5 through new primes p6^e6 and p7^e7 to reach w
    have hC1 : 1 ≤ C_COV := by decide
    obtain ⟨D6, hD6_dvd, hcov6⟩ := covered_lift_new_prime hp6 hcop_t6 hC1 hD5_dvd hcov5
      (by dsimp [C_COV]; omega) e6
    have hU6_ge : 700000 ≤ p6 ^ e6 * U5 := le_trans hU5_ge (Nat.le_mul_of_pos_left _ (pow_pos hp6.pos _))
    obtain ⟨D7, hD7_dvd, hcov7⟩ := covered_lift_new_prime hp7 hcop_67 hC1 hD6_dvd hcov6
      (by dsimp [C_COV]; omega) e7
    set Uw := p7 ^ e7 * (p6 ^ e6 * U5)
    have hUw_7w : 7 * w ≤ 10 * Uw := by
      have hw_eq : w = m5 * (K5 * p6 ^ e6 * p7 ^ e7) := by
        dsimp [w]; rw [← h5_eq]; ring
      have hUw_eq : Uw = (K5 * p6 ^ e6 * p7 ^ e7) * U0 := by
        dsimp [Uw]; rw [hU5_eq]; ring
      rw [hw_eq, hUw_eq]
      calc 7 * (m5 * (K5 * p6 ^ e6 * p7 ^ e7))
          = (7 * m5) * (K5 * p6 ^ e6 * p7 ^ e7) := by ring
        _ ≤ (10 * U0) * (K5 * p6 ^ e6 * p7 ^ e7) := Nat.mul_le_mul_right _ hU0_7m
        _ = 10 * ((K5 * p6 ^ e6 * p7 ^ e7) * U0) := by ring
    -- Step 3: verify lifting step for p8: (p8 + 1) * (C_COV + 1) <= Uw + 3
    have hstep8 : (p8 + 1) * (C_COV + 1) ≤ Uw + 3 := by
      by_cases hw_big : W_LIM ≤ w
      · have hp8_lt : p8 < 10 ^ 7 := by
          have h1 : w * p8 < LIMIT := by
            have : w * p8 ≤ w * p8 ^ e8 := Nat.mul_le_mul_left w (Nat.le_self_pow (by omega) p8)
            rw [hn_eq] at hsize; exact lt_of_le_of_lt this hsize
          have h2 : W_LIM * p8 < LIMIT := lt_of_le_of_lt (Nat.mul_le_mul_right p8 hw_big) h1
          dsimp [W_LIM, LIMIT] at h2; omega
        dsimp [W_LIM, C_COV] at hw_big ⊢; omega
      · have hw_small : w < W_LIM := by omega
        have hDw200 : 200 ≤ 2 * w - sw := by
          unfold checkTripleDw at hdw_ok
          by_cases hr19 : r = 19
          · have hbeq : (r == 19) = true := beq_iff_eq.mpr hr19
            simp only [hbeq, ↓reduceIte] at hdw_ok
            have he3_4 : 4 ≤ e3 := hrex hr19
            have h81 : (81 : ℕ) = 3 ^ 4 := by decide
            have h121 : (121 : ℕ) = powSum 3 4 := by decide
            rw [h81, h121] at hdw_ok
            exact loopE3Dw_sound hr hs ht hp6 hp7 hp8 he13_lo he13_hi her hes het he6 he7 he8
              htp6 hp67 hp78 hsex hcop_13r hcop_rs hcop_st hcop_t6 hcop_67 hw_small hab_w
              (by rwa [← hn_eq]) (primeCover_tailAfter ht23) hp6_ge29 21 4 he3_4 (by omega) hdw_ok
          · have hbeq : (r == 19) = false := beq_false_of_ne hr19
            simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hdw_ok
            have h9 : (9 : ℕ) = 3 ^ 2 := by decide
            have h13 : (13 : ℕ) = powSum 3 2 := by decide
            rw [h9, h13] at hdw_ok
            exact loopE3Dw_sound hr hs ht hp6 hp7 hp8 he13_lo he13_hi her hes het he6 he7 he8
              htp6 hp67 hp78 hsex hcop_13r hcop_rs hcop_st hcop_t6 hcop_67 hw_small hab_w
              (by rwa [← hn_eq]) (primeCover_tailAfter ht23) hp6_ge29 23 2 he3_lo (by omega) hdw_ok
        have hdef_w : sw < 2 * w := by omega
        have hDp8 : (2 * w - sw) * p8 < 2 * w := by
          have hcore := ab_tail1 hp8.one_lt hp8.one_lt le_rfl hab_w
          set D := 2 * w - sw
          have hsum : sw + D = 2 * w := by omega
          set q1 := p8 - 1
          have hq_eq : p8 = q1 + 1 := by have := hp8.pos; omega
          rw [hq_eq] at hcore ⊢
          have hm1 : (sw + D) * (q1 + 1) = 2 * w * (q1 + 1) := congrArg (· * (q1 + 1)) hsum
          have hex1 : (sw + D) * (q1 + 1) = sw * (q1 + 1) + D * (q1 + 1) := by ring
          have hex2 : 2 * w * (q1 + 1) = 2 * w * q1 + 2 * w := by ring
          omega
        have h100p8 : 100 * p8 < w := by
          have : 200 * p8 ≤ (2 * w - sw) * p8 := Nat.mul_le_mul_right p8 hDw200
          omega
        have hw_ge : 800000 ≤ w := by
          have h1 : m5 ≤ w := Nat.le_of_dvd hw_pos hm5_dvd_w
          have h2 : 800000 ≤ m5 := by
            have hr17 : 17 ≤ r := by
              rcases h_rst with ⟨hr', _⟩ | ⟨hr', _⟩ | ⟨hr', _⟩ <;> omega
            have hs19 : 19 ≤ s := by
              rcases h_rst with ⟨_, hs'⟩ | ⟨_, hs'⟩ | ⟨_, hs'⟩ <;> omega
            dsimp [m5]
            have hle : 9 * 13 * 17 * 19 * 23 ≤ 9 * 13 * r * s * t :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (9 * 13) hr17) hs19) ht23
            exact le_trans (by decide) hle
          omega
        dsimp [C_COV]; omega
    -- Step 4: lift D7 through p8^e8 to reach n!
    obtain ⟨D8, hD8_dvd, hcov8⟩ := covered_lift_new_prime hp8 hcop_w8 hC1 hD7_dvd hcov7 hstep8 e8
    rw [← hn_eq] at hD8_dvd
    have hUn_7n : 7 * n ≤ 10 * (p8 ^ e8 * Uw) := by
      rw [hn_eq]
      calc 7 * (w * p8 ^ e8) = (7 * w) * p8 ^ e8 := by ring
        _ ≤ (10 * Uw) * p8 ^ e8 := Nat.mul_le_mul_right _ hUw_7w
        _ = 10 * (p8 ^ e8 * Uw) := by ring
    -- Step 5: upper bound 6 * E < n implies E <= p8^e8 * Uw
    have h6E : 6 * E < n := by
      set m_no3 := 13 ^ e13 * r ^ er * s ^ es * t ^ et * p6 ^ e6 * p7 ^ e7 * p8 ^ e8
      have hm_pos : 0 < m_no3 := by
        dsimp [m_no3]
        exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
          (pow_pos (by omega) e13) (pow_pos hr.pos er)) (pow_pos hs.pos es))
          (pow_pos ht.pos et)) (pow_pos hp6.pos e6)) (pow_pos hp7.pos e7)) (pow_pos hp8.pos e8)
      have hcop3m : Nat.Coprime 3 m_no3 := by
        have c1 : Nat.Coprime 3 (13 ^ e13) := (Nat.prime_three.coprime_iff_not_dvd.mpr (by decide)).pow_right _
        have c2 : Nat.Coprime 3 (r ^ er) := (Nat.prime_three.coprime_iff_not_dvd.mpr fun h => by
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hr).mp h; omega).pow_right _
        have c3 : Nat.Coprime 3 (s ^ es) := (Nat.prime_three.coprime_iff_not_dvd.mpr fun h => by
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hs).mp h; omega).pow_right _
        have c4 : Nat.Coprime 3 (t ^ et) := (Nat.prime_three.coprime_iff_not_dvd.mpr fun h => by
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three ht).mp h; omega).pow_right _
        have c5 : Nat.Coprime 3 (p6 ^ e6) := (Nat.prime_three.coprime_iff_not_dvd.mpr fun h => by
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp6).mp h; omega).pow_right _
        have c6 : Nat.Coprime 3 (p7 ^ e7) := (Nat.prime_three.coprime_iff_not_dvd.mpr fun h => by
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp7).mp h; omega).pow_right _
        have c7 : Nat.Coprime 3 (p8 ^ e8) := (Nat.prime_three.coprime_iff_not_dvd.mpr fun h => by
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp8).mp h; omega).pow_right _
        dsimp [m_no3]
        exact (((((c1.mul_right c2).mul_right c3).mul_right c4).mul_right c5).mul_right c6).mul_right c7
      have hn3 : n = 3 ^ e3 * m_no3 := by rw [hn_eq]; dsimp [m_no3]; ring
      exact excess_lt_div6 he3_lo hm_pos hcop3m hn3 hprim
    have hE_le : E ≤ p8 ^ e8 * Uw := by omega
    obtain ⟨T, hT, hTsum⟩ := hcov8 E hE_ge hE_le
    have hD8_sub : D8 ⊆ n.properDivisors := fun d hd => Nat.mem_properDivisors.mpr (hD8_dvd d hd)
    exact pseudoperfect_of_excess_subset hab_n (hT.trans hD8_sub) hTsum

-- Pure analytic bounds `p6 < 61` and `p7 < 149`
lemma p6_lt_61 {n r s t p6 p7 p8 e3 e13 er es et e6 e7 e8 : ℕ}
    (hr : r.Prime) (hs : s.Prime) (ht : t.Prime) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (h13r : 13 < r) (hrs : r < s) (hst : s < t) (htp6 : t < p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (hr17 : 17 ≤ r) (hs19 : 19 ≤ s) (ht23 : 23 ≤ t)
    (hn_eq : n = 3 ^ e3 * 13 ^ e13 * r ^ er * s ^ es * t ^ et * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (hab_n : n.Abundant) : p6 < 61 := by
  by_contra hge; push Not at hge
  have h13p : Nat.Prime 13 := by decide
  have hab_raw : 2 * n < sigma 1 n := by rw [sigma_one_apply]; exact Nat.abundant_iff_sum_divisors.mp hab_n
  have hcop3_13 : Nat.Coprime (3 ^ e3) (13 ^ e13) := coprime_pow_of_lt Nat.prime_three h13p (by omega)
  have hcop_13r : Nat.Coprime (3 ^ e3 * 13 ^ e13) (r ^ er) :=
    (coprime_pow_of_lt Nat.prime_three hr (by omega)).mul_left (coprime_pow_of_lt h13p hr h13r)
  have hcop_rs : Nat.Coprime (3 ^ e3 * 13 ^ e13 * r ^ er) (s ^ es) :=
    ((coprime_pow_of_lt Nat.prime_three hs (by omega)).mul_left (coprime_pow_of_lt h13p hs (by omega))).mul_left
      (coprime_pow_of_lt hr hs hrs)
  have hcop_st : Nat.Coprime (3 ^ e3 * 13 ^ e13 * r ^ er * s ^ es) (t ^ et) :=
    (((coprime_pow_of_lt Nat.prime_three ht (by omega)).mul_left (coprime_pow_of_lt h13p ht (by omega))).mul_left
      (coprime_pow_of_lt hr ht (by omega))).mul_left (coprime_pow_of_lt hs ht hst)
  have hcop_t6 : Nat.Coprime (3 ^ e3 * 13 ^ e13 * r ^ er * s ^ es * t ^ et) (p6 ^ e6) :=
    ((((coprime_pow_of_lt Nat.prime_three hp6 (by omega)).mul_left (coprime_pow_of_lt h13p hp6 (by omega))).mul_left
      (coprime_pow_of_lt hr hp6 (by omega))).mul_left (coprime_pow_of_lt hs hp6 (by omega))).mul_left
      (coprime_pow_of_lt ht hp6 htp6)
  have hcop_67 : Nat.Coprime (3 ^ e3 * 13 ^ e13 * r ^ er * s ^ es * t ^ et * p6 ^ e6) (p7 ^ e7) :=
    (((((coprime_pow_of_lt Nat.prime_three hp7 (by omega)).mul_left (coprime_pow_of_lt h13p hp7 (by omega))).mul_left
      (coprime_pow_of_lt hr hp7 (by omega))).mul_left (coprime_pow_of_lt hs hp7 (by omega))).mul_left
      (coprime_pow_of_lt ht hp7 (by omega))).mul_left (coprime_pow_of_lt hp6 hp7 (by omega))
  have hcop_w8 : Nat.Coprime (3 ^ e3 * 13 ^ e13 * r ^ er * s ^ es * t ^ et * p6 ^ e6 * p7 ^ e7) (p8 ^ e8) :=
    ((((((coprime_pow_of_lt Nat.prime_three hp8 (by omega)).mul_left (coprime_pow_of_lt h13p hp8 (by omega))).mul_left
      (coprime_pow_of_lt hr hp8 (by omega))).mul_left (coprime_pow_of_lt hs hp8 (by omega))).mul_left
      (coprime_pow_of_lt ht hp8 (by omega))).mul_left (coprime_pow_of_lt hp6 hp8 (by omega))).mul_left
      (coprime_pow_of_lt hp7 hp8 (by omega))
  have hsig : sigma 1 n = powSum 3 e3 * powSum 13 e13 * powSum r er * powSum s es * powSum t et *
      powSum p6 e6 * powSum p7 e7 * powSum p8 e8 := by
    rw [hn_eq, sigma_mul_coprime hcop_w8, sigma_mul_coprime hcop_67, sigma_mul_coprime hcop_t6,
        sigma_mul_coprime hcop_st, sigma_mul_coprime hcop_rs, sigma_mul_coprime hcop_13r,
        sigma_mul_coprime hcop3_13, ← powSum_eq_sigma Nat.prime_three, ← powSum_eq_sigma h13p,
        ← powSum_eq_sigma hr, ← powSum_eq_sigma hs, ← powSum_eq_sigma ht, ← powSum_eq_sigma hp6,
        ← powSum_eq_sigma hp7, ← powSum_eq_sigma hp8]
  have h1 := powSum_ratio_le (e := e3) (by omega : 1 < 3) (by omega : 1 < 3) le_rfl
  have h2 := powSum_ratio_le (e := e13) (by omega : 1 < 13) (by omega : 1 < 13) le_rfl
  have h3 := powSum_ratio_le (e := er) hr.one_lt (by omega : 1 < 17) hr17
  have h4 := powSum_ratio_le (e := es) hs.one_lt (by omega : 1 < 19) hs19
  have h5 := powSum_ratio_le (e := et) ht.one_lt (by omega : 1 < 23) ht23
  have h6 := powSum_ratio_le (e := e6) hp6.one_lt (by omega : 1 < 61) hge
  have h7 := powSum_ratio_le (e := e7) hp7.one_lt (by omega : 1 < 63) (by omega)
  have h8 := powSum_ratio_le (e := e8) hp8.one_lt (by omega : 1 < 65) (by omega)
  have hprod : sigma 1 n * (2 * 12 * 16 * 18 * 22 * 60 * 62 * 64) <
      n * (3 * 13 * 17 * 19 * 23 * 61 * 63 * 65) := by
    have hm1 := Nat.mul_lt_mul'' h1 h2
    have hm2 := Nat.mul_lt_mul'' hm1 h3
    have hm3 := Nat.mul_lt_mul'' hm2 h4
    have hm4 := Nat.mul_lt_mul'' hm3 h5
    have hm5 := Nat.mul_lt_mul'' hm4 h6
    have hm6 := Nat.mul_lt_mul'' hm5 h7
    have hm7 := Nat.mul_lt_mul'' hm6 h8
    have hl : sigma 1 n * (2 * 12 * 16 * 18 * 22 * 60 * 62 * 64) =
        powSum 3 e3 * 2 * (powSum 13 e13 * 12) * (powSum r er * 16) * (powSum s es * 18) *
          (powSum t et * 22) * (powSum p6 e6 * 60) * (powSum p7 e7 * 62) * (powSum p8 e8 * 64) := by
      rw [hsig]; ring
    have hr' : n * (3 * 13 * 17 * 19 * 23 * 61 * 63 * 65) =
        3 ^ e3 * 3 * (13 ^ e13 * 13) * (r ^ er * 17) * (s ^ es * 19) *
          (t ^ et * 23) * (p6 ^ e6 * 61) * (p7 ^ e7 * 63) * (p8 ^ e8 * 65) := by
      rw [hn_eq]; ring
    rw [hl, hr']
    simpa only [Nat.reduceSub] using hm7
  have hnum : 3 * 13 * 17 * 19 * 23 * 61 * 63 * 65 ≤ 2 * (2 * 12 * 16 * 18 * 22 * 60 * 62 * 64) := by decide
  have h2n : 2 * n * (2 * 12 * 16 * 18 * 22 * 60 * 62 * 64) < sigma 1 n * (2 * 12 * 16 * 18 * 22 * 60 * 62 * 64) :=
    Nat.mul_lt_mul_of_pos_right hab_raw (by decide)
  have hle' : n * (3 * 13 * 17 * 19 * 23 * 61 * 63 * 65) ≤ 2 * n * (2 * 12 * 16 * 18 * 22 * 60 * 62 * 64) := by
    calc n * (3 * 13 * 17 * 19 * 23 * 61 * 63 * 65)
        ≤ n * (2 * (2 * 12 * 16 * 18 * 22 * 60 * 62 * 64)) := Nat.mul_le_mul_left n hnum
      _ = 2 * n * (2 * 12 * 16 * 18 * 22 * 60 * 62 * 64) := by ring
  omega

lemma p7_lt_149 {n r s t p6 p7 p8 e3 e13 er es et e6 e7 e8 : ℕ}
    (hr : r.Prime) (hs : s.Prime) (ht : t.Prime) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (h13r : 13 < r) (hrs : r < s) (hst : s < t) (htp6 : t < p6) (hp67 : p6 < p7) (hp78 : p7 + 2 ≤ p8)
    (hr17 : 17 ≤ r) (hs19 : 19 ≤ s) (ht23 : 23 ≤ t) (hp6_29 : 29 ≤ p6)
    (hn_eq : n = 3 ^ e3 * 13 ^ e13 * r ^ er * s ^ es * t ^ et * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (hab_n : n.Abundant) : p7 < 149 := by
  by_contra hge; push Not at hge
  have h13p : Nat.Prime 13 := by decide
  have hab_raw : 2 * n < sigma 1 n := by rw [sigma_one_apply]; exact Nat.abundant_iff_sum_divisors.mp hab_n
  have hcop3_13 : Nat.Coprime (3 ^ e3) (13 ^ e13) := coprime_pow_of_lt Nat.prime_three h13p (by omega)
  have hcop_13r : Nat.Coprime (3 ^ e3 * 13 ^ e13) (r ^ er) :=
    (coprime_pow_of_lt Nat.prime_three hr (by omega)).mul_left (coprime_pow_of_lt h13p hr h13r)
  have hcop_rs : Nat.Coprime (3 ^ e3 * 13 ^ e13 * r ^ er) (s ^ es) :=
    ((coprime_pow_of_lt Nat.prime_three hs (by omega)).mul_left (coprime_pow_of_lt h13p hs (by omega))).mul_left
      (coprime_pow_of_lt hr hs hrs)
  have hcop_st : Nat.Coprime (3 ^ e3 * 13 ^ e13 * r ^ er * s ^ es) (t ^ et) :=
    (((coprime_pow_of_lt Nat.prime_three ht (by omega)).mul_left (coprime_pow_of_lt h13p ht (by omega))).mul_left
      (coprime_pow_of_lt hr ht (by omega))).mul_left (coprime_pow_of_lt hs ht hst)
  have hcop_t6 : Nat.Coprime (3 ^ e3 * 13 ^ e13 * r ^ er * s ^ es * t ^ et) (p6 ^ e6) :=
    ((((coprime_pow_of_lt Nat.prime_three hp6 (by omega)).mul_left (coprime_pow_of_lt h13p hp6 (by omega))).mul_left
      (coprime_pow_of_lt hr hp6 (by omega))).mul_left (coprime_pow_of_lt hs hp6 (by omega))).mul_left
      (coprime_pow_of_lt ht hp6 htp6)
  have hcop_67 : Nat.Coprime (3 ^ e3 * 13 ^ e13 * r ^ er * s ^ es * t ^ et * p6 ^ e6) (p7 ^ e7) :=
    (((((coprime_pow_of_lt Nat.prime_three hp7 (by omega)).mul_left (coprime_pow_of_lt h13p hp7 (by omega))).mul_left
      (coprime_pow_of_lt hr hp7 (by omega))).mul_left (coprime_pow_of_lt hs hp7 (by omega))).mul_left
      (coprime_pow_of_lt ht hp7 (by omega))).mul_left (coprime_pow_of_lt hp6 hp7 hp67)
  have hcop_w8 : Nat.Coprime (3 ^ e3 * 13 ^ e13 * r ^ er * s ^ es * t ^ et * p6 ^ e6 * p7 ^ e7) (p8 ^ e8) :=
    ((((((coprime_pow_of_lt Nat.prime_three hp8 (by omega)).mul_left (coprime_pow_of_lt h13p hp8 (by omega))).mul_left
      (coprime_pow_of_lt hr hp8 (by omega))).mul_left (coprime_pow_of_lt hs hp8 (by omega))).mul_left
      (coprime_pow_of_lt ht hp8 (by omega))).mul_left (coprime_pow_of_lt hp6 hp8 (by omega))).mul_left
      (coprime_pow_of_lt hp7 hp8 (by omega))
  have hsig : sigma 1 n = powSum 3 e3 * powSum 13 e13 * powSum r er * powSum s es * powSum t et *
      powSum p6 e6 * powSum p7 e7 * powSum p8 e8 := by
    rw [hn_eq, sigma_mul_coprime hcop_w8, sigma_mul_coprime hcop_67, sigma_mul_coprime hcop_t6,
        sigma_mul_coprime hcop_st, sigma_mul_coprime hcop_rs, sigma_mul_coprime hcop_13r,
        sigma_mul_coprime hcop3_13, ← powSum_eq_sigma Nat.prime_three, ← powSum_eq_sigma h13p,
        ← powSum_eq_sigma hr, ← powSum_eq_sigma hs, ← powSum_eq_sigma ht, ← powSum_eq_sigma hp6,
        ← powSum_eq_sigma hp7, ← powSum_eq_sigma hp8]
  have h1 := powSum_ratio_le (e := e3) (by omega : 1 < 3) (by omega : 1 < 3) le_rfl
  have h2 := powSum_ratio_le (e := e13) (by omega : 1 < 13) (by omega : 1 < 13) le_rfl
  have h3 := powSum_ratio_le (e := er) hr.one_lt (by omega : 1 < 17) hr17
  have h4 := powSum_ratio_le (e := es) hs.one_lt (by omega : 1 < 19) hs19
  have h5 := powSum_ratio_le (e := et) ht.one_lt (by omega : 1 < 23) ht23
  have h6 := powSum_ratio_le (e := e6) hp6.one_lt (by omega : 1 < 29) hp6_29
  have h7 := powSum_ratio_le (e := e7) hp7.one_lt (by omega : 1 < 149) hge
  have h8 := powSum_ratio_le (e := e8) hp8.one_lt (by omega : 1 < 151) (by omega)
  have hprod : sigma 1 n * (2 * 12 * 16 * 18 * 22 * 28 * 148 * 150) <
      n * (3 * 13 * 17 * 19 * 23 * 29 * 149 * 151) := by
    have hm1 := Nat.mul_lt_mul'' h1 h2
    have hm2 := Nat.mul_lt_mul'' hm1 h3
    have hm3 := Nat.mul_lt_mul'' hm2 h4
    have hm4 := Nat.mul_lt_mul'' hm3 h5
    have hm5 := Nat.mul_lt_mul'' hm4 h6
    have hm6 := Nat.mul_lt_mul'' hm5 h7
    have hm7 := Nat.mul_lt_mul'' hm6 h8
    have hl : sigma 1 n * (2 * 12 * 16 * 18 * 22 * 28 * 148 * 150) =
        powSum 3 e3 * 2 * (powSum 13 e13 * 12) * (powSum r er * 16) * (powSum s es * 18) *
          (powSum t et * 22) * (powSum p6 e6 * 28) * (powSum p7 e7 * 148) * (powSum p8 e8 * 150) := by
      rw [hsig]; ring
    have hr' : n * (3 * 13 * 17 * 19 * 23 * 29 * 149 * 151) =
        3 ^ e3 * 3 * (13 ^ e13 * 13) * (r ^ er * 17) * (s ^ es * 19) *
          (t ^ et * 23) * (p6 ^ e6 * 29) * (p7 ^ e7 * 149) * (p8 ^ e8 * 151) := by
      rw [hn_eq]; ring
    rw [hl, hr']
    simpa only [Nat.reduceSub] using hm7
  have hnum : 3 * 13 * 17 * 19 * 23 * 29 * 149 * 151 ≤ 2 * (2 * 12 * 16 * 18 * 22 * 28 * 148 * 150) := by decide
  have h2n : 2 * n * (2 * 12 * 16 * 18 * 22 * 28 * 148 * 150) < sigma 1 n * (2 * 12 * 16 * 18 * 22 * 28 * 148 * 150) :=
    Nat.mul_lt_mul_of_pos_right hab_raw (by decide)
  have hle' : n * (3 * 13 * 17 * 19 * 23 * 29 * 149 * 151) ≤ 2 * n * (2 * 12 * 16 * 18 * 22 * 28 * 148 * 150) := by
    calc n * (3 * 13 * 17 * 19 * 23 * 29 * 149 * 151)
        ≤ n * (2 * (2 * 12 * 16 * 18 * 22 * 28 * 148 * 150)) := Nat.mul_le_mul_left n hnum
      _ = 2 * n * (2 * 12 * 16 * 18 * 22 * 28 * 148 * 150) := by ring
  omega

lemma rst_seven_cases {r s t : ℕ} (ht : t.Prime) (hst : s < t) (ht_odd : t % 2 = 1)
    (h_rst : (r = 17 ∧ s = 19) ∨ (r = 17 ∧ s = 23) ∨ (r = 19 ∧ s = 23))
    (ht_hi : t ≤ if r = 19 then 29 else if s = 23 then 31 else 37) :
    (r = 17 ∧ s = 19 ∧ t = 23) ∨ (r = 17 ∧ s = 19 ∧ t = 29) ∨
    (r = 17 ∧ s = 19 ∧ t = 31) ∨ (r = 17 ∧ s = 19 ∧ t = 37) ∨
    (r = 17 ∧ s = 23 ∧ t = 29) ∨ (r = 17 ∧ s = 23 ∧ t = 31) ∨
    (r = 19 ∧ s = 23 ∧ t = 29) := by
  have hne21 : t ≠ 21 := fun h => by subst h; exact absurd ht (by decide)
  have hne25 : t ≠ 25 := fun h => by subst h; exact absurd ht (by decide)
  have hne27 : t ≠ 27 := fun h => by subst h; exact absurd ht (by decide)
  have hne33 : t ≠ 33 := fun h => by subst h; exact absurd ht (by decide)
  have hne35 : t ≠ 35 := fun h => by subst h; exact absurd ht (by decide)
  rcases h_rst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have ht37 : t ≤ 37 := by simpa using ht_hi
    have hcases : t = 23 ∨ t = 29 ∨ t = 31 ∨ t = 37 := by omega
    rcases hcases with rfl | rfl | rfl | rfl <;> simp
  · have ht31 : t ≤ 31 := by simpa using ht_hi
    have hcases : t = 29 ∨ t = 31 := by omega
    rcases hcases with rfl | rfl <;> simp
  · have ht29 : t ≤ 29 := by simpa using ht_hi
    have ht_eq : t = 29 := by omega
    subst ht_eq; simp

theorem main :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R1.H4 := by
  intro n r s t ps hsize _hodd hab_n hprim hcard hsort he3_lo he3_hi he13_hi h_rst ht_hi hrex hsex
  have hn_pos : 0 < n := by
    have h := Nat.abundant_iff_sum_divisors.mp hab_n
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0; simp at h
  have hn_ne0 : n ≠ 0 := hn_pos.ne'
  have hps_len : ps.length = 3 := by
    have hlen : (n.primeFactors.sort).length = 8 := by rw [Finset.length_sort, hcard]
    rw [hsort] at hlen; simp at hlen; omega
  rcases ps with _ | ⟨p6, _ | ⟨p7, _ | ⟨p8, _ | ⟨_, _⟩⟩⟩⟩
  · simp at hps_len
  · simp at hps_len
  · simp at hps_len
  · have hpw : ([3, 13, r, s, t, p6, p7, p8] : List ℕ).Pairwise (· < ·) := by
      rw [← hsort]; exact n.primeFactors.sortedLT_sort.pairwise
    have hmem_pf : ∀ x ∈ ([3, 13, r, s, t, p6, p7, p8] : List ℕ), x ∈ n.primeFactors := by
      intro x hx; rw [← hsort] at hx
      exact (Finset.mem_sort (r := (· ≤ ·))).mp hx
    have hprime_of : ∀ x ∈ ([3, 13, r, s, t, p6, p7, p8] : List ℕ), x.Prime :=
      fun x hx => Nat.prime_of_mem_primeFactors (hmem_pf x hx)
    have hr : r.Prime := hprime_of r (by simp)
    have hs : s.Prime := hprime_of s (by simp)
    have ht : t.Prime := hprime_of t (by simp)
    have hp6 : p6.Prime := hprime_of p6 (by simp)
    have hp7 : p7.Prime := hprime_of p7 (by simp)
    have hp8 : p8.Prime := hprime_of p8 (by simp)
    have hpw1 := (List.pairwise_cons.mp hpw).2
    have hpw2 := (List.pairwise_cons.mp hpw1).2
    have hpw3 := (List.pairwise_cons.mp hpw2).2
    have hpw4 := (List.pairwise_cons.mp hpw3).2
    have hpw5 := (List.pairwise_cons.mp hpw4).2
    have hpw6 := (List.pairwise_cons.mp hpw5).2
    have h13r : 13 < r := (List.pairwise_cons.mp hpw1).1 r (by simp)
    have hrs : r < s := (List.pairwise_cons.mp hpw2).1 s (by simp)
    have hst : s < t := (List.pairwise_cons.mp hpw3).1 t (by simp)
    have htp6_lt : t < p6 := (List.pairwise_cons.mp hpw4).1 p6 (by simp)
    have hp67_lt : p6 < p7 := (List.pairwise_cons.mp hpw5).1 p7 (by simp)
    have hp78_lt : p7 < p8 := (List.pairwise_cons.mp hpw6).1 p8 (by simp)
    have hodd_pr : ∀ p : ℕ, p.Prime → 3 ≤ p → p % 2 = 1 := by
      intro p hp hp3
      rcases hp.eq_two_or_odd with rfl | h1
      · omega
      · exact h1
    have ht_odd := hodd_pr t ht (by omega)
    have hp6_odd := hodd_pr p6 hp6 (by omega)
    have hp7_odd := hodd_pr p7 hp7 (by omega)
    have hp8_odd := hodd_pr p8 hp8 (by omega)
    have htp6 : t + 2 ≤ p6 := by omega
    have hp67 : p6 + 2 ≤ p7 := by omega
    have hp78 : p7 + 2 ≤ p8 := by omega
    have hpf_eq : n.primeFactors = ({3, 13, r, s, t, p6, p7, p8} : Finset ℕ) := by
      have h1 : n.primeFactors = n.primeFactors.sort.toFinset := by ext x; simp
      rw [h1, hsort]; ext x; simp
    have hprod_eq : n = 3 ^ n.factorization 3 * 13 ^ n.factorization 13 * r ^ n.factorization r *
        s ^ n.factorization s * t ^ n.factorization t * p6 ^ n.factorization p6 *
        p7 ^ n.factorization p7 * p8 ^ n.factorization p8 := by
      have hf := Nat.prod_factorization_pow_eq_self hn_ne0
      rw [Finsupp.prod, Nat.support_factorization, hpf_eq] at hf
      rw [Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
          Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
          Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
          Finset.prod_insert (by simp; omega), Finset.prod_singleton] at hf
      linarith only [hf,
        show 3 ^ n.factorization 3 * (13 ^ n.factorization 13 * (r ^ n.factorization r *
          (s ^ n.factorization s * (t ^ n.factorization t * (p6 ^ n.factorization p6 *
          (p7 ^ n.factorization p7 * p8 ^ n.factorization p8)))))) =
          3 ^ n.factorization 3 * 13 ^ n.factorization 13 * r ^ n.factorization r *
          s ^ n.factorization s * t ^ n.factorization t * p6 ^ n.factorization p6 *
          p7 ^ n.factorization p7 * p8 ^ n.factorization p8 by ring]
    have hpos_fac : ∀ p ∈ ([3, 13, r, s, t, p6, p7, p8] : List ℕ), 1 ≤ n.factorization p := by
      intro p hp
      have hm := hmem_pf p hp
      exact (Nat.prime_of_mem_primeFactors hm).factorization_pos_of_dvd hn_ne0 (Nat.dvd_of_mem_primeFactors hm)
    have he13_lo : 1 ≤ n.factorization 13 := hpos_fac 13 (by simp)
    have her : 1 ≤ n.factorization r := hpos_fac r (by simp)
    have hes : 1 ≤ n.factorization s := hpos_fac s (by simp)
    have het : 1 ≤ n.factorization t := hpos_fac t (by simp)
    have he6 : 1 ≤ n.factorization p6 := hpos_fac p6 (by simp)
    have he7 : 1 ≤ n.factorization p7 := hpos_fac p7 (by simp)
    have he8 : 1 ≤ n.factorization p8 := hpos_fac p8 (by simp)
    have ht23 : 23 ≤ t := by
      have hne21 : t ≠ 21 := fun h => by subst h; exact absurd ht (by decide)
      rcases h_rst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    have hp6_ge29 : 29 ≤ p6 := by
      have hne25 : p6 ≠ 25 := fun h => by subst h; exact absurd hp6 (by decide)
      have hne27 : p6 ≠ 27 := fun h => by subst h; exact absurd hp6 (by decide)
      omega
    have hr17 : 17 ≤ r := by rcases h_rst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    have hs19 : 19 ≤ s := by rcases h_rst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    have hp6_lt : p6 < 61 := p6_lt_61 hr hs ht hp6 hp7 hp8 h13r hrs hst htp6_lt hp67 hp78
      hr17 hs19 ht23 hprod_eq hab_n
    have hp7_lt : p7 < 149 := p7_lt_149 hr hs ht hp6 hp7 hp8 h13r hrs hst htp6_lt hp67_lt hp78
      hr17 hs19 ht23 hp6_ge29 hprod_eq hab_n
    have htriples := rst_seven_cases ht hst ht_odd h_rst ht_hi
    have hsize' : n < LIMIT := hsize
    rcases htriples with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact solve_triple hr hs ht hp6 hp7 hp8 h13r hrs hst ht23 htp6 hp67 hp78 hp6_ge29 hp6_lt hp7_lt
        h_rst (by decide) he3_lo he3_hi hrex he13_lo he13_hi her hes het he6 he7 he8 hsex
        hprod_eq hsize' hab_n hprim ok_cov_1 ok_se_1 ok_dw_1
    · exact solve_triple hr hs ht hp6 hp7 hp8 h13r hrs hst ht23 htp6 hp67 hp78 hp6_ge29 hp6_lt hp7_lt
        h_rst (by decide) he3_lo he3_hi hrex he13_lo he13_hi her hes het he6 he7 he8 hsex
        hprod_eq hsize' hab_n hprim ok_cov_2 ok_se_2 ok_dw_2
    · exact solve_triple hr hs ht hp6 hp7 hp8 h13r hrs hst ht23 htp6 hp67 hp78 hp6_ge29 hp6_lt hp7_lt
        h_rst (by decide) he3_lo he3_hi hrex he13_lo he13_hi her hes het he6 he7 he8 hsex
        hprod_eq hsize' hab_n hprim ok_cov_3 ok_se_3 ok_dw_3
    · exact solve_triple hr hs ht hp6 hp7 hp8 h13r hrs hst ht23 htp6 hp67 hp78 hp6_ge29 hp6_lt hp7_lt
        h_rst (by decide) he3_lo he3_hi hrex he13_lo he13_hi her hes het he6 he7 he8 hsex
        hprod_eq hsize' hab_n hprim ok_cov_4 ok_se_4 ok_dw_4
    · exact solve_triple hr hs ht hp6 hp7 hp8 h13r hrs hst ht23 htp6 hp67 hp78 hp6_ge29 hp6_lt hp7_lt
        h_rst (by decide) he3_lo he3_hi hrex he13_lo he13_hi her hes het he6 he7 he8 hsex
        hprod_eq hsize' hab_n hprim ok_cov_5 ok_se_5 ok_dw_5
    · exact solve_triple hr hs ht hp6 hp7 hp8 h13r hrs hst ht23 htp6 hp67 hp78 hp6_ge29 hp6_lt hp7_lt
        h_rst (by decide) he3_lo he3_hi hrex he13_lo he13_hi her hes het he6 he7 he8 hsex
        hprod_eq hsize' hab_n hprim ok_cov_6 ok_se_6 ok_dw_6
    · exact solve_triple hr hs ht hp6 hp7 hp8 h13r hrs hst ht23 htp6 hp67 hp78 hp6_ge29 hp6_lt hp7_lt
        h_rst (by decide) he3_lo he3_hi hrex he13_lo he13_hi her hes het he6 he7 he8 hsex
        hprod_eq hsize' hab_n hprim ok_cov_7 ok_se_7 ok_dw_7
  · simp at hps_len

end OMA.OddWeird8H4

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R1.H4 :=
  OMA.OddWeird8H4.main
