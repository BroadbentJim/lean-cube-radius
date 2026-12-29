module

public import CubeRadius.Target
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Filter Real
open scoped Topology

namespace CubeRadius.Scales

def L (n : ℕ) : ℝ := log n
def k (n : ℕ) : ℝ := (n : ℝ) ^ (2 / 3 : ℝ) * L n ^ (1 / 3 : ℝ)
def R (n : ℕ) : ℝ := n / √(k n)
def θ (n : ℕ) : ℝ := k n ^ 2 / (n : ℝ) ^ 2
def h (n : ℕ) : ℕ := ⌈(n : ℝ) ^ (1 / 20 : ℝ)⌉₊
def q (n : ℕ) : ℕ := ⌈(n : ℝ) / (h n + 1 : ℝ)⌉₊
def a (n : ℕ) : ℝ := √(L n) / 100

variable {n : ℕ}

theorem dim_pos (hn : 2 ≤ n) : 0 < (n : ℝ) := by
  exact_mod_cast (show 0 < n by omega)

theorem L_pos (hn : 2 ≤ n) : 0 < L n :=
  log_pos (by exact_mod_cast (show 1 < n by omega))

theorem k_pos (hn : 2 ≤ n) : 0 < k n := by
  have := L_pos hn
  have := dim_pos hn
  unfold k
  positivity

theorem scale_positive (hn : 2 ≤ n) : 0 < scale n := by
  exact div_pos (rpow_pos_of_pos (dim_pos hn) _) (rpow_pos_of_pos (L_pos hn) _)

theorem θ_pos (hn : 2 ≤ n) : 0 < θ n :=
  div_pos (pow_pos (k_pos hn) _) (pow_pos (dim_pos hn) _)

theorem k_cube (hn : 2 ≤ n) : k n ^ 3 = (n : ℝ) ^ 2 * L n := by
  rw [k, mul_pow, ← rpow_mul_natCast (dim_pos hn).le, ← rpow_mul_natCast (L_pos hn).le]
  norm_num

theorem k_eq_scale_mul_sqrt (hn : 2 ≤ n) : k n = scale n * √(L n) := by
  unfold k scale
  change _ = (n : ℝ) ^ (2 / 3 : ℝ) / (L n ^ (1 / 6 : ℝ)) * _
  rw [sqrt_eq_rpow, show (1 / 2 : ℝ) = 1 / 3 + 1 / 6 by norm_num,
    rpow_add (L_pos hn)]
  have := L_pos hn
  field_simp

theorem k_mul_scale_sq (hn : 2 ≤ n) : k n * scale n ^ 2 = (n : ℝ) ^ 2 := by
  apply mul_right_cancel₀ (L_pos hn).ne'
  calc
    _ = k n * (scale n * √(L n)) ^ 2 := by rw [mul_pow, sq_sqrt (L_pos hn).le]; ring
    _ = _ := by rw [← k_eq_scale_mul_sqrt hn, ← k_cube hn]; ring

theorem R_eq_scale (hn : 2 ≤ n) : R n = scale n := by
  have hk := k_pos hn
  have hs := scale_positive hn
  apply (div_eq_iff (sqrt_pos.2 hk).ne').2
  rw [← sqrt_sq (dim_pos hn).le, ← k_mul_scale_sq hn, sqrt_mul hk.le, sqrt_sq hs.le, mul_comm]

theorem θ_mul_R_sq (hn : 2 ≤ n) : θ n * R n ^ 2 = k n := by
  rw [θ, R_eq_scale hn, ← k_mul_scale_sq hn]
  have := k_pos hn
  have := scale_positive hn
  field_simp

theorem θ_mul_k (hn : 2 ≤ n) : θ n * k n = L n := by
  rw [θ, div_mul_eq_mul_div, ← pow_succ, k_cube hn, mul_comm]
  exact mul_div_cancel_right₀ _ (pow_ne_zero _ (dim_pos hn).ne')

theorem k_div_R (hn : 2 ≤ n) : k n / R n = √(L n) := by
  rw [R_eq_scale hn, k_eq_scale_mul_sqrt hn, mul_comm]
  exact mul_div_cancel_right₀ _ (scale_positive hn).ne'

theorem mean_cost (hn : 2 ≤ n) : θ n * (k n / a n ^ 2) = 10000 := by
  rw [← mul_div_assoc, θ_mul_k hn, a, div_pow, sq_sqrt (L_pos hn).le]
  have := L_pos hn
  field_simp
  norm_num

theorem h_bounds (hn : 2 ≤ n) :
    (n : ℝ) ^ (1 / 20 : ℝ) ≤ h n ∧ (h n : ℝ) ≤ 2 * (n : ℝ) ^ (1 / 20 : ℝ) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hroot := one_le_rpow hn1 (by norm_num : (0 : ℝ) ≤ 1 / 20)
  exact ⟨Nat.le_ceil _, (Nat.ceil_lt_add_one (zero_le_one.trans hroot)).le.trans (by linarith)⟩

theorem h_one_le (hn : 2 ≤ n) : (1 : ℝ) ≤ h n := by
  apply le_trans _ (h_bounds hn).1
  exact one_le_rpow (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num)

theorem q_bounds (hn : 2 ≤ n) :
    (n : ℝ) ≤ q n * (h n + 1 : ℝ) ∧ (q n : ℝ) * h n ≤ 2 * n := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hle : (h n : ℝ) ≤ n := by
    rw [Nat.cast_le, h, Nat.ceil_le]
    simpa using rpow_le_rpow_of_exponent_le hn1 (by norm_num : (1 / 20 : ℝ) ≤ 1)
  have hp : (0 : ℝ) < h n + 1 := by positivity
  refine ⟨(div_le_iff₀ hp).1 (Nat.le_ceil _), ?_⟩
  have hq : (q n : ℝ) ≤ (n : ℝ) / (h n + 1 : ℝ) + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  calc
    _ ≤ ((n : ℝ) / (h n + 1 : ℝ) + 1) * h n := by gcongr
    _ = (n : ℝ) * h n / (h n + 1 : ℝ) + h n := by rw [add_mul, div_mul_eq_mul_div, one_mul]
    _ ≤ (n : ℝ) + n := add_le_add ((div_le_iff₀ hp).2 (by nlinarith)) hle
    _ = _ := by ring

theorem tendsto_L : Tendsto L atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem tendsto_h : Tendsto (fun n => (h n : ℝ)) atTop atTop :=
  tendsto_atTop_mono (fun _ => Nat.le_ceil _)
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 20)).comp tendsto_natCast_atTop_atTop)

theorem log_power_bound (degree : ℕ) {power eps : ℝ} (hp : 0 < power) (he : 0 < eps) :
    ∀ᶠ n : ℕ in atTop, L n ^ degree ≤ eps * (n : ℝ) ^ power := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    ((isLittleO_log_rpow_rpow_atTop (degree : ℝ) hp).bound he)] with n hn
  simpa [L, Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg (Nat.cast_nonneg n) power)]
    using (le_abs_self _).trans (show |log (n : ℝ) ^ (degree : ℝ)| ≤ _ from hn)

theorem eventual_beta : ∀ᶠ n in atTop, k n * L n / n ≤ 1 / (h n : ℝ) ^ 6 := by
  filter_upwards [eventually_ge_atTop 2, log_power_bound 4
    (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num : (0 : ℝ) < 1 / 2 ^ 18)] with n hn hlog
  have hn' := dim_pos hn
  have hh := zero_lt_one.trans_le (h_one_le hn)
  rw [div_le_div_iff₀ hn' (by positivity), one_mul]
  apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) hn'.le
  calc
    _ = (n : ℝ) ^ 2 * L n ^ 4 * (h n : ℝ) ^ 18 := by
      rw [mul_pow, mul_pow, k_cube hn]; ring
    _ ≤ (n : ℝ) ^ 2 * (1 / 2 ^ 18 * (n : ℝ) ^ (1 / 10 : ℝ)) *
        (2 * (n : ℝ) ^ (1 / 20 : ℝ)) ^ 18 := by
      have := (h_bounds hn).2
      gcongr
    _ = _ := by
      rw [mul_pow, ← rpow_mul_natCast hn'.le]
      rw [show (n : ℝ) ^ 2 * (1 / 2 ^ 18 * (n : ℝ) ^ (1 / 10 : ℝ)) *
          (2 ^ 18 * (n : ℝ) ^ ((1 / 20 : ℝ) * ↑(18 : ℕ))) =
          (n : ℝ) ^ 2 * ((n : ℝ) ^ (1 / 10 : ℝ) * (n : ℝ) ^ ((1 / 20 : ℝ) * ↑(18 : ℕ))) by ring,
          ← rpow_add hn']
      norm_num
      ring

structure Regime (n : ℕ) : Prop where
  dim : 2 ≤ n
  log : 1 ≤ L n
  small : k n * L n * (h n : ℝ) ^ 6 ≤ n

theorem eventual_regime : ∀ᶠ n in atTop, Regime n := by
  filter_upwards [eventually_ge_atTop 2, tendsto_L.eventually_ge_atTop 1, eventual_beta]
    with n hn hlog hb
  have hh := zero_lt_one.trans_le (h_one_le hn)
  rw [div_le_div_iff₀ (dim_pos hn) (by positivity), one_mul] at hb
  exact ⟨hn, hlog, hb⟩

theorem Regime.k_small (hr : Regime n) : k n * (h n : ℝ) ^ 6 ≤ n := by
  apply le_trans _ hr.small
  gcongr
  exact le_mul_of_one_le_right (k_pos hr.dim).le hr.log

theorem Regime.scale_le_k (hr : Regime n) : scale n ≤ k n := by
  rw [k_eq_scale_mul_sqrt hr.dim]
  exact le_mul_of_one_le_right (scale_positive hr.dim).le (one_le_sqrt.mpr hr.log)

theorem Regime.h_sq_le_k (hr : Regime n) : (h n : ℝ) ^ 2 ≤ k n := by
  have hk := k_pos hr.dim
  apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) hk.le
  rw [← pow_mul, k_cube hr.dim]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from le_trans (by decide) hr.dim)
  have hk1 : 1 ≤ k n := one_le_mul_of_one_le_of_one_le
    (one_le_rpow hn1 (by norm_num)) (one_le_rpow hr.log (by norm_num))
  exact le_trans (le_mul_of_one_le_left (by positivity) hk1)
    (hr.k_small.trans ((le_self_pow₀ hn1 (by decide : 2 ≠ 0)).trans
      (le_mul_of_one_le_right (by positivity) hr.log)))

theorem Regime.n_log_le_k_sq (hr : Regime n) : n * L n ≤ k n ^ 2 := by
  have hk := k_pos hr.dim
  have hkn : k n ≤ n := (le_mul_of_one_le_right hk.le
    (one_le_pow₀ (h_one_le hr.dim))).trans hr.k_small
  apply le_of_mul_le_mul_left _ hk
  rw [← pow_succ', k_cube hr.dim, sq, mul_assoc]
  exact mul_le_mul_of_nonneg_right hkn (mul_nonneg (dim_pos hr.dim).le (L_pos hr.dim).le)

theorem Regime.n_le_k_sq (hr : Regime n) : (n : ℝ) ≤ k n ^ 2 :=
  (le_mul_of_one_le_right (dim_pos hr.dim).le hr.log).trans hr.n_log_le_k_sq

theorem tendsto_k : Tendsto k atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ tendsto_h
  filter_upwards [eventual_regime] with n hr
  exact (le_self_pow₀ (h_one_le hr.dim) (by decide : 2 ≠ 0)).trans hr.h_sq_le_k

theorem tendsto_k_div_n : Tendsto (fun n => k n / n) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    tendsto_h.inv_tendsto_atTop
  · filter_upwards [eventual_regime] with n hr using div_nonneg (k_pos hr.dim).le (dim_pos hr.dim).le
  · filter_upwards [eventual_regime] with n hr
    have hh := zero_lt_one.trans_le (h_one_le hr.dim)
    change k n / (n : ℝ) ≤ (h n : ℝ)⁻¹
    rw [← one_div, div_le_div_iff₀ (dim_pos hr.dim) (by positivity), one_mul]
    exact le_trans (mul_le_mul_of_nonneg_left (le_self_pow₀ (h_one_le hr.dim)
      (by decide : 6 ≠ 0)) (k_pos hr.dim).le) hr.k_small

def B₀ : ℝ := 2 ^ 18
def K₀ : ℝ := 2 ^ 22
def a₀ : ℝ := 1 / 2 ^ 16
def t (n : ℕ) : ℝ := a₀ * scale n
def lowerK (n : ℕ) : ℕ := ⌈K₀ * t n * √(L n)⌉₊
def lam (n : ℕ) : ℝ := lowerK n / t n

theorem B₀_large : 256 * 600 < B₀ := by norm_num [B₀]
theorem a₀_pos : 0 < a₀ := by norm_num [a₀]
theorem t_pos (hn : 2 ≤ n) : 0 < t n := mul_pos a₀_pos (scale_positive hn)

theorem lowerK_bounds (hn : 2 ≤ n) :
    64 * k n ≤ lowerK n ∧ (lowerK n : ℝ) < 64 * k n + 1 := by
  have hbase : K₀ * t n * √(L n) = 64 * k n := by
    rw [k_eq_scale_mul_sqrt hn, K₀, t, a₀]; ring
  rw [lowerK, hbase]
  have := k_pos hn
  exact ⟨Nat.le_ceil _, Nat.ceil_lt_add_one (by positivity)⟩

theorem lowerK_pos (hn : 2 ≤ n) : 0 < (lowerK n : ℝ) :=
  lt_of_lt_of_le (mul_pos (by norm_num) (k_pos hn)) (lowerK_bounds hn).1

theorem lam_pos (hn : 2 ≤ n) : 0 < lam n := div_pos (lowerK_pos hn) (t_pos hn)

theorem lam_mul_t (hn : 2 ≤ n) : lam n * t n = lowerK n :=
  div_mul_cancel₀ _ (t_pos hn).ne'

theorem lowerK_sq (hn : 2 ≤ n) :
    K₀ ^ 2 * t n ^ 2 * L n ≤ (lowerK n : ℝ) ^ 2 := by
  have ht := t_pos hn
  have hK : 0 < K₀ := by norm_num [K₀]
  have hb := pow_le_pow_left₀ (by positivity) (Nat.le_ceil (K₀ * t n * √(L n))) 2
  rwa [mul_pow, mul_pow, sq_sqrt (L_pos hn).le] at hb

theorem lower_ratio_limit :
    Tendsto (fun n => (lowerK n : ℝ) * t n ^ 2 / (n : ℝ) ^ 2) atTop
      (𝓝 (1 / 2 ^ 26)) := by
  have he : Tendsto (fun n => (64 + 1 / k n) * a₀ ^ 2) atTop (𝓝 (1 / 2 ^ 26)) := by
    have hl := (tendsto_const_nhds (x := (64 : ℝ)) |>.add tendsto_k.inv_tendsto_atTop).mul_const
      (a₀ ^ 2)
    norm_num [a₀, one_div] at hl ⊢
    exact hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hs := scale_positive hn
    have hk := k_pos hn
    rw [le_div_iff₀ (pow_pos (dim_pos hn) _), ← k_mul_scale_sq hn, t]
    calc
      _ = 64 * k n * (a₀ * scale n) ^ 2 := by rw [a₀]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (lowerK_bounds hn).1 (sq_nonneg _)
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hk := k_pos hn
    rw [div_le_iff₀ (pow_pos (dim_pos hn) _), ← k_mul_scale_sq hn, t]
    calc
      _ ≤ (64 * k n + 1) * (a₀ * scale n) ^ 2 :=
        mul_le_mul_of_nonneg_right (lowerK_bounds hn).2.le (sq_nonneg _)
      _ = _ := by field_simp

theorem eventual_lower_parameters :
    ∀ᶠ n in atTop, t n ≤ n ∧ 16 ≤ lowerK n ∧ 128 * (lowerK n : ℝ) ≤ n ∧
      38400 * lowerK n * t n ^ 2 < (n : ℝ) ^ 2 := by
  filter_upwards [eventual_regime, tendsto_k.eventually_ge_atTop 1,
    tendsto_k_div_n.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10000)),
    lower_ratio_limit.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) / 2 ^ 26 < 1 / 38400))]
      with n hr hk hkn hlim
  have hn := dim_pos hr.dim
  have hs := scale_positive hr.dim
  have hl := lowerK_bounds hr.dim
  rw [div_lt_iff₀ hn] at hkn
  rw [div_lt_iff₀ (pow_pos hn _)] at hlim
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold t a₀
    linarith only [hr.scale_le_k, hkn, hn]
  · exact_mod_cast (show (16 : ℝ) ≤ lowerK n by linarith only [hl.1, hk])
  · linarith only [hl.2, hkn, hk]
  · linarith only [hlim]

def listLength (n r : ℕ) : ℕ :=
  ⌈12 * (n : ℝ) + 6200 * B₀ * t n ^ 2 * r / lowerK n⌉₊

def recordBound (n r : ℕ) : ℕ :=
  2 ^ (2 * n) * (n ^ 10) ^ listLength n r

def entropy (n r : ℕ) : ℝ :=
  (130 * (n : ℝ) + 62000 * B₀ * t n ^ 2 * r / lowerK n) * L n

theorem alphabet_bound (hn : 2 ≤ n) :
    1 + 2 * n ^ 2 * (2 * n ^ 5 + 1) ≤ n ^ 10 := by
  have h7 : 1 ≤ n ^ 7 := Nat.one_le_pow 7 n (by omega)
  have h27 : n ^ 2 ≤ n ^ 7 := Nat.pow_le_pow_right (by omega) (by decide)
  calc
    _ = 1 + 4 * n ^ 7 + 2 * n ^ 2 := by ring
    _ ≤ 8 * n ^ 7 := by omega
    _ ≤ n ^ 3 * n ^ 7 := Nat.mul_le_mul_right _ (by simpa using Nat.pow_le_pow_left hn 3)
    _ = _ := by ring

theorem record_log_le (hn : 2 ≤ n) (r : ℕ) :
    log (recordBound n r : ℝ) ≤ entropy n r := by
  have hdim := dim_pos hn
  have hb : 0 < B₀ := by norm_num [B₀]
  have he : (listLength n r : ℝ) <
      12 * (n : ℝ) + 6200 * B₀ * t n ^ 2 * r / lowerK n + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : log 2 ≤ L n := log_le_log (by norm_num) h2
  unfold recordBound entropy
  push_cast
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow]
  push_cast
  change _ * log 2 + _ * (10 * L n) ≤ _
  calc
    _ ≤ 2 * (n : ℝ) * L n + (listLength n r : ℝ) * (10 * L n) := by gcongr
    _ = (2 * (n : ℝ) + 10 * listLength n r) * L n := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (L_pos hn).le
      rw [show 62000 * B₀ * t n ^ 2 * r / lowerK n =
        10 * (6200 * B₀ * t n ^ 2 * r / lowerK n) by ring]
      linarith only [he, h2]

theorem Regime.lowerK_sq_ge (hr : Regime n) :
    4096 * (n : ℝ) * L n ≤ (lowerK n : ℝ) ^ 2 := by
  have hk := k_pos hr.dim
  calc
    _ ≤ 4096 * k n ^ 2 := by rw [mul_assoc]; gcongr; exact hr.n_log_le_k_sq
    _ = (64 * k n) ^ 2 := by ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (lowerK_bounds hr.dim).1 2

theorem entropy_budget (hr : Regime n) {r : ℕ} (hkr : lowerK n ≤ r) :
    entropy n r ≤ (r : ℝ) ^ 2 / 2 := by
  have hle : (lowerK n : ℝ) ≤ r := by exact_mod_cast hkr
  have hk := lowerK_pos hr.dim
  have hbase := hr.lowerK_sq_ge.trans (pow_le_pow_left₀ hk.le hle 2)
  have hcoeff : 62000 * B₀ * t n ^ 2 * L n ≤ (lowerK n : ℝ) ^ 2 / 4 := by
    have hb := lowerK_sq hr.dim
    have hnonneg := mul_nonneg (sq_nonneg (t n)) (L_pos hr.dim).le
    norm_num [B₀, K₀] at hb ⊢
    linarith only [hb, hnonneg]
  have hterm : 62000 * B₀ * t n ^ 2 * r / lowerK n * L n ≤ (r : ℝ) ^ 2 / 4 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hk]
    calc
      _ = (62000 * B₀ * t n ^ 2 * L n) * r := by ring
      _ ≤ ((lowerK n : ℝ) ^ 2 / 4) * r := by gcongr
      _ = (lowerK n : ℝ) * r / 4 * lowerK n := by ring
      _ ≤ (r : ℝ) * r / 4 * lowerK n := by gcongr
      _ = _ := by ring
  rw [entropy, add_mul]
  linarith only [hterm, hbase, sq_nonneg (r : ℝ)]

theorem eventual_entropy_budget :
    ∀ᶠ n in atTop, ∀ r : ℕ, lowerK n ≤ r → log (recordBound n r : ℝ) ≤ (r : ℝ) ^ 2 / 2 := by
  filter_upwards [eventual_regime] with n hr r hkr
  exact (record_log_le hr.dim r).trans (entropy_budget hr hkr)

theorem record_cost (hr : Regime n) {r : ℕ} (hkr : lowerK n ≤ r) :
    (recordBound n r : ℝ) * (8 * (n : ℝ) ^ 4 * (2 : ℝ)⁻¹ ^ (2 * r ^ 2)) ≤
      8 * (n : ℝ) ^ 4 * exp (-((2 * log 2 - 1 / 2) * (lowerK n : ℝ) ^ 2)) := by
  have hdim := dim_pos hr.dim
  have hrb : 0 < (recordBound n r : ℝ) := by unfold recordBound; push_cast; positivity
  have hlog := (record_log_le hr.dim r).trans (entropy_budget hr hkr)
  have hs : (lowerK n : ℝ) ^ 2 ≤ (r : ℝ) ^ 2 := by gcongr
  have hc : 0 ≤ 2 * log 2 - 1 / 2 := by linarith [log_two_gt_d9]
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← log_le_iff_le_exp (by positivity), log_mul hrb.ne' (by positivity),
    log_pow, log_inv]
  push_cast
  linarith only [hlog, mul_le_mul_of_nonneg_left hs hc]

theorem union_cost (hr : Regime n) :
    8 * (n : ℝ) ^ 4 * (n + 2 : ℝ) *
        exp (-((2 * log 2 - 1 / 2) * (lowerK n : ℝ) ^ 2)) ≤ exp (-(n : ℝ)) := by
  have hdim := dim_pos hr.dim
  have hn : (2 : ℝ) ≤ n := by exact_mod_cast hr.dim
  have hb : 4096 * (n : ℝ) ≤ (lowerK n : ℝ) ^ 2 :=
    (le_mul_of_one_le_right (by positivity) hr.log).trans hr.lowerK_sq_ge
  have hc : 1 / 2 ≤ 2 * log 2 - 1 / 2 := by linarith [log_two_gt_d9]
  rw [← log_le_iff_le_exp (by positivity), log_mul (by positivity) (by positivity),
    log_exp, log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg (lowerK n : ℝ)), hb, hn,
    log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8), log_le_sub_one_of_pos hdim,
    log_le_sub_one_of_pos (by positivity : (0 : ℝ) < n + 2)]

theorem total_record_cost (hr : Regime n) :
    (∑ r ∈ Finset.Icc (lowerK n) (lowerK n + n + 1),
      (recordBound n r : ℝ) * (8 * (n : ℝ) ^ 4 * (2 : ℝ)⁻¹ ^ (2 * r ^ 2))) ≤ exp (-(n : ℝ)) := by
  refine le_trans (Finset.sum_le_sum (fun r hr' => record_cost hr (Finset.mem_Icc.mp hr').1)) ?_
  rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc,
    show lowerK n + n + 1 + 1 - lowerK n = n + 2 by omega]
  push_cast
  rw [← mul_assoc, mul_comm ((n : ℝ) + 2)]
  exact union_cost hr

theorem large_record_test {r : ℕ} (hr : 16 ≤ r) :
    600 * (r : ℝ) ^ 2 < (r / 8 : ℕ) * (B₀ * (r : ℝ) / 16) := by
  have hr' : (16 : ℝ) ≤ r := by exact_mod_cast hr
  have hl : (r : ℝ) ≤ 16 * ((r / 8 : ℕ) : ℝ) :=
    by exact_mod_cast (show r ≤ 16 * (r / 8) by omega)
  have hp : 0 < (r : ℝ) := by linarith
  calc
    _ < B₀ * (r : ℝ) ^ 2 / 256 := by
      linarith only [mul_lt_mul_of_pos_right B₀_large (pow_pos hp 2)]
    _ = ((r : ℝ) / 16) * (B₀ * r / 16) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by unfold B₀; positivity)

theorem trace_budget (hn : 2 ≤ n) {r : ℕ} (hkr : lowerK n ≤ r) :
    9 * (r : ℝ) + 6 * lam n * t n ≤ 15 * (r : ℝ) := by
  rw [mul_assoc, lam_mul_t hn]
  linarith only [show (lowerK n : ℝ) ≤ r by exact_mod_cast hkr]

theorem eventual_small_record_test :
    ∀ᶠ n in atTop, ∀ (r : ℕ) (u energy : ℝ), r < 4 * lowerK n →
      u ≤ 16 * r → 0 ≤ energy →
      lam n * (n - u) ≤ √energy * √(lam n) * √(t n) → 600 * (r : ℝ) ^ 2 < energy := by
  filter_upwards [eventually_ge_atTop 2, eventual_lower_parameters]
    with n hn hparams r u energy hr hu he hcs
  have hdim := dim_pos hn
  have hk := lowerK_pos hn
  have ht := t_pos hn
  have hl := lam_pos hn
  have hr' : (r : ℝ) < 4 * lowerK n := by exact_mod_cast hr
  have hhalf : (n : ℝ) / 2 ≤ n - u := by linarith only [hr', hu, hparams.2.2.1]
  have hlin := (mul_le_mul_of_nonneg_left hhalf hl.le).trans hcs
  have hsq := pow_le_pow_left₀ (by positivity) hlin 2
  rw [mul_pow, mul_pow, mul_pow, sq_sqrt he, sq_sqrt hl.le, sq_sqrt ht.le] at hsq
  have htrace : lam n * (n : ℝ) ^ 2 ≤ 4 * energy * t n := by
    apply le_of_mul_le_mul_left _ hl
    linarith only [hsq]
  by_contra! hbad
  have he' := hbad.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hr'.le 2) (by norm_num))
  have hbound : (lowerK n : ℝ) * (n : ℝ) ^ 2 ≤
      lowerK n * (38400 * lowerK n * t n ^ 2) := by
    calc
      _ = lam n * (n : ℝ) ^ 2 * t n := by rw [mul_right_comm, lam_mul_t hn]
      _ ≤ (4 * energy * t n) * t n := by gcongr
      _ ≤ (4 * (600 * (4 * lowerK n : ℝ) ^ 2) * t n) * t n := by gcongr
      _ = _ := by ring
  exact (not_le.mpr hparams.2.2.2) (le_of_mul_le_mul_left hbound hk)

theorem eventual_grid_error (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ δ : ℝ, δ ^ 2 ≤ C / (n : ℝ) ^ 5 →
      2 * δ ^ 2 ≤ lam n ∧ √(6 * t n) * δ ≤ 1 := by
  filter_upwards [eventually_ge_atTop 2, eventual_lower_parameters,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (6 * C)] with n hn hp hc δ hδ
  have ht := t_pos hn
  have hdim := dim_pos hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hk : (16 : ℝ) ≤ lowerK n := by exact_mod_cast hp.2.1
  have hb : 6 * t n * δ ^ 2 ≤ 1 := by
    calc
      _ ≤ 6 * (n : ℝ) * (C / (n : ℝ) ^ 5) :=
        mul_le_mul (by gcongr; exact hp.1) hδ (sq_nonneg _) (by positivity)
      _ = 6 * C * n / (n : ℝ) ^ 5 := by ring
      _ ≤ 1 := by
        rw [div_le_iff₀ (by positivity), one_mul]
        exact le_trans (mul_le_mul_of_nonneg_right hc hdim.le)
          (by rw [← sq]; exact pow_le_pow_right₀ hn1 (by decide))
  constructor
  · rw [lam, le_div_iff₀ ht]
    linarith only [hk, hb]
  · apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) zero_le_one
    rw [mul_pow, sq_sqrt (by positivity), one_pow]
    exact hb

theorem eventual_log_vs_h (degree : ℕ) {D ε : ℝ} (hD : 0 < D) (he : 0 < ε) :
    ∀ᶠ n in atTop, D * L n ^ degree ≤ ε * h n := by
  filter_upwards [eventually_ge_atTop 2,
    log_power_bound degree (by norm_num : (0 : ℝ) < 1 / 20) (div_pos he hD)] with n hn hlog
  calc
    _ ≤ D * (ε / D * (n : ℝ) ^ (1 / 20 : ℝ)) := mul_le_mul_of_nonneg_left hlog hD.le
    _ = ε * (n : ℝ) ^ (1 / 20 : ℝ) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (h_bounds hn).1 he.le

theorem eventual_moment_bound (C : ℝ) :
    ∀ᶠ n in atTop, C * exp ((a n + 1) ^ 2) ≤ (h n : ℝ) ^ (1 / 4 : ℝ) := by
  filter_upwards [eventually_ge_atTop 2, tendsto_L.eventually_ge_atTop 1000,
    tendsto_L.eventually_ge_atTop (200 * C)] with n hn hbig hc
  have hdim := dim_pos hn
  have ha : (a n + 1) ^ 2 ≤ L n / 200 := by
    have hs : a n ^ 2 = L n / 10000 := by
      rw [a, div_pow, sq_sqrt (L_pos hn).le]; norm_num
    nlinarith only [hs, hbig, sq_nonneg (a n - 1)]
  calc
    _ ≤ exp (L n / 200) * exp ((a n + 1) ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith only [hc, add_one_le_exp (L n / 200)])
        (exp_pos _).le
    _ ≤ exp (L n * (1 / 20 * (1 / 4))) := by
      rw [← exp_add, exp_le_exp]; linarith
    _ = ((n : ℝ) ^ (1 / 20 : ℝ)) ^ (1 / 4 : ℝ) := by
      rw [← rpow_mul hdim.le, rpow_def_of_pos hdim, L]
    _ ≤ _ := rpow_le_rpow (by positivity) (h_bounds hn).1 (by norm_num)

theorem eventual_inverse_moment :
    ∀ᶠ n in atTop, ∀ m : ℝ, √(2 / π) * exp (-((a n + 1) ^ 2) / 2) ≤ m →
      1 / m ^ 2 ≤ (h n : ℝ) ^ (1 / 4 : ℝ) := by
  filter_upwards [eventual_moment_bound (π / 2)] with n hn m hm
  have hp := Real.pi_pos
  have hpos : 0 < √(2 / π) * exp (-((a n + 1) ^ 2) / 2) := by positivity
  calc
    _ ≤ 1 / (√(2 / π) * exp (-((a n + 1) ^ 2) / 2)) ^ 2 := by gcongr
    _ = π / 2 * exp ((a n + 1) ^ 2) := by
      rw [mul_pow, sq_sqrt (by positivity), sq, ← exp_add,
        show -((a n + 1) ^ 2) / 2 + -((a n + 1) ^ 2) / 2 = -((a n + 1) ^ 2) by ring,
        exp_neg]
      field_simp
    _ ≤ _ := hn

theorem Regime.k_le_R_log (hr : Regime n) : k n ≤ R n * L n := by
  rw [R_eq_scale hr.dim, k_eq_scale_mul_sqrt hr.dim]
  exact mul_le_mul_of_nonneg_left
    (sqrt_le_iff.mpr ⟨(L_pos hr.dim).le, le_self_pow₀ hr.log (by decide)⟩)
    (scale_positive hr.dim).le

theorem Regime.beta_bound (hr : Regime n) {β : ℝ} (hb : β ≤ k n * L n / n) :
    β * (h n : ℝ) ^ 6 ≤ 1 := by
  apply le_trans (mul_le_mul_of_nonneg_right hb (by positivity))
  rw [div_mul_eq_mul_div, div_le_iff₀ (dim_pos hr.dim), one_mul]
  exact hr.small

theorem q_beta_bound (hn : 2 ≤ n) {β : ℝ} (hb : β ≤ k n * L n / n) :
    q n * β * h n ≤ 2 * k n * L n := by
  have hdim := dim_pos hn
  have hl := L_pos hn
  have hk := k_pos hn
  calc
    _ = (q n : ℝ) * h n * β := by ring
    _ ≤ (q n : ℝ) * h n * (k n * L n / n) := by gcongr
    _ ≤ 2 * n * (k n * L n / n) :=
      mul_le_mul_of_nonneg_right (q_bounds hn).2 (by positivity)
    _ = _ := by field_simp

theorem Regime.reserve_bound (hr : Regime n) {C f : ℝ} (hC : 0 ≤ C)
    (hf : f ≤ C * k n * L n ^ 2) :
    f * (h n : ℝ) ^ 3 * h n ≤ 2 * C * L n * q n := by
  have hh := h_one_le hr.dim
  have hl := L_pos hr.dim
  have hk := k_pos hr.dim
  apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le hh)
  calc
    _ = f * (h n : ℝ) ^ 5 := by ring
    _ ≤ C * k n * L n ^ 2 * (h n : ℝ) ^ 6 :=
      (mul_le_mul_of_nonneg_right hf (by positivity : (0 : ℝ) ≤ (h n : ℝ) ^ 5)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hh (by decide)) (by positivity))
    _ = C * L n * (k n * L n * (h n : ℝ) ^ 6) := by ring
    _ ≤ C * L n * (q n * (h n + 1 : ℝ)) :=
      mul_le_mul_of_nonneg_left (hr.small.trans (q_bounds hr.dim).1) (by positivity)
    _ ≤ C * L n * (q n * (2 * (h n : ℝ))) := by gcongr; linarith
    _ = _ := by ring

theorem eventual_reserve {C ε : ℝ} (hC : 0 < C) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ f : ℝ, f ≤ C * k n * L n ^ 2 → f * (h n : ℝ) ^ 3 ≤ ε * q n := by
  filter_upwards [eventual_regime, eventual_log_vs_h 1 (mul_pos (by norm_num : (0 : ℝ) < 2) hC)
    he] with n hr hb f hf
  rw [pow_one] at hb
  apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le (h_one_le hr.dim))
  exact (hr.reserve_bound hC.le hf).trans
    ((mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (q n))).trans_eq (by ring))

theorem Regime.accuracy_bounds (hr : Regime n) {C β f w : ℝ}
    (hC : 0 ≤ C) (hb : 0 ≤ β) (hb' : β ≤ k n * L n / n)
    (hf : f ≤ C * k n * L n ^ 2) (hw : 0 ≤ w) (hw' : w ≤ h n) :
    (2 * q n * β + h n * β * f * w) * h n ≤ (4 + C) * L n ^ 3 * R n ∧
    2 * f / (h n : ℝ) ^ 2 * h n ≤ 2 * C * L n ^ 3 * R n := by
  have hh := h_one_le hr.dim
  have hh' := zero_lt_one.trans_le hh
  have hl := L_pos hr.dim
  have hk := k_pos hr.dim
  have hfirst : 2 * q n * β * h n ≤ 4 * k n * L n ^ 2 := by
    calc
      _ = 2 * (q n * β * h n) := by ring
      _ ≤ 2 * (2 * k n * L n) := mul_le_mul_of_nonneg_left (q_beta_bound hr.dim hb') (by norm_num)
      _ = 4 * k n * L n := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_self_pow₀ hr.log (by decide)) (by positivity)
  have hsecond : h n * β * f * w * h n ≤ C * k n * L n ^ 2 := by
    have hb'' : β * ((h n : ℝ) ^ 2 * w) ≤ 1 := by
      apply le_trans _ (hr.beta_bound hb')
      apply mul_le_mul_of_nonneg_left _ hb
      calc
        _ ≤ (h n : ℝ) ^ 2 * h n := by gcongr
        _ = (h n : ℝ) ^ 3 := by ring
        _ ≤ _ := pow_le_pow_right₀ hh (by decide)
    calc
      _ = f * (β * ((h n : ℝ) ^ 2 * w)) := by ring
      _ ≤ C * k n * L n ^ 2 * 1 := mul_le_mul hf hb'' (by positivity) (by positivity)
      _ = _ := mul_one _
  constructor
  · rw [add_mul]
    calc
      _ ≤ 4 * k n * L n ^ 2 + C * k n * L n ^ 2 := add_le_add hfirst hsecond
      _ = (4 + C) * L n ^ 2 * k n := by ring
      _ ≤ (4 + C) * L n ^ 2 * (R n * L n) :=
        mul_le_mul_of_nonneg_left hr.k_le_R_log (by positivity)
      _ = _ := by ring
  · calc
      _ = 2 * f / h n := by field_simp
      _ ≤ 2 * C * k n * L n ^ 2 := by
        rw [div_le_iff₀ hh']
        exact (show 2 * f ≤ 2 * C * k n * L n ^ 2 by linarith only [hf]).trans
          (le_mul_of_one_le_right (by positivity) hh)
      _ = 2 * C * L n ^ 2 * k n := by ring
      _ ≤ 2 * C * L n ^ 2 * (R n * L n) := mul_le_mul_of_nonneg_left hr.k_le_R_log (by positivity)
      _ = _ := by ring

theorem eventual_accuracy {C ε : ℝ} (hC : 0 < C) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ β f w : ℝ, 0 ≤ β → β ≤ k n * L n / n →
      f ≤ C * k n * L n ^ 2 → 0 ≤ w → w ≤ (h n : ℝ) ^ (1 / 4 : ℝ) →
      2 * q n * β + h n * β * f * w ≤ ε * R n ∧
      2 * f / (h n : ℝ) ^ 2 ≤ ε * R n := by
  filter_upwards [eventual_regime, eventual_log_vs_h 3 (by positivity : 0 < 4 + C) he,
    eventual_log_vs_h 3 (by positivity : 0 < 2 * C) he] with n hr h1 h2 β f w hb hb' hf hw hw'
  have hh := h_one_le hr.dim
  have hR : 0 ≤ R n := (R_eq_scale hr.dim).symm ▸ (scale_positive hr.dim).le
  have hw'' : w ≤ h n := hw'.trans (by
    simpa using rpow_le_rpow_of_exponent_le hh (by norm_num : (1 / 4 : ℝ) ≤ 1))
  obtain ⟨hb1,hb2⟩ := hr.accuracy_bounds hC.le hb hb' hf hw hw''
  constructor
  · apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le hh)
    exact hb1.trans ((mul_le_mul_of_nonneg_right h1 hR).trans_eq (by ring))
  · apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le hh)
    exact hb2.trans ((mul_le_mul_of_nonneg_right h2 hR).trans_eq (by ring))

theorem Regime.group_bound (hr : Regime n) {β : ℝ} (hb : β ≤ k n * L n / n) :
    (q n * β + √(k n)) * h n ≤ 3 * k n * L n := by
  have hk := k_pos hr.dim
  have hh := (le_sqrt (Nat.cast_nonneg _) hk.le).mpr hr.h_sq_le_k
  have hroot : √(k n) * h n ≤ k n :=
    (mul_le_mul_of_nonneg_left hh (sqrt_nonneg _)).trans_eq (mul_self_sqrt hk.le)
  have hle := le_mul_of_one_le_right hk.le hr.log
  linarith only [hroot, hle, q_beta_bound hr.dim hb]

theorem Regime.variance_bound (hr : Regime n) {β w : ℝ}
    (hb : 0 ≤ β) (hb' : β ≤ k n * L n / n) (hw : 0 ≤ w)
    (hw' : w ≤ (h n : ℝ) ^ (1 / 4 : ℝ)) :
    (θ n * w * √(k n * (q n * β + √(k n)))) ^ 2 * √(h n : ℝ) ≤ 3 * L n ^ 3 := by
  have hk := k_pos hr.dim
  have ht := θ_pos hr.dim
  have hws : w ^ 2 ≤ √(h n : ℝ) := by
    apply le_trans (pow_le_pow_left₀ hw hw' 2)
    rw [← rpow_mul_natCast (Nat.cast_nonneg _), sqrt_eq_rpow]; norm_num
  rw [mul_pow, mul_pow, sq_sqrt (by positivity)]
  calc
    _ ≤ θ n ^ 2 * √(h n : ℝ) * (k n * (q n * β + √(k n))) * √(h n : ℝ) := by gcongr
    _ = θ n ^ 2 * k n * ((q n * β + √(k n)) * h n) := by
      calc
        _ = θ n ^ 2 * k n * (q n * β + √(k n)) * √(h n : ℝ) ^ 2 := by ring
        _ = _ := by rw [sq_sqrt (Nat.cast_nonneg _)]; ring
    _ ≤ θ n ^ 2 * k n * (3 * k n * L n) :=
      mul_le_mul_of_nonneg_left (hr.group_bound hb') (by positivity)
    _ = 3 * (θ n * k n) ^ 2 * L n := by ring
    _ = _ := by rw [θ_mul_k hr.dim]; ring

theorem eventual_variance {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ β w : ℝ, 0 ≤ β → β ≤ k n * L n / n →
      0 ≤ w → w ≤ (h n : ℝ) ^ (1 / 4 : ℝ) →
      θ n * w * √(k n * (q n * β + √(k n))) ≤ ε ∧
      θ n * w * (q n * β + √(k n)) ≤ ε := by
  filter_upwards [eventual_regime, eventual_log_vs_h 6 (by norm_num : (0 : ℝ) < 9)
    (pow_pos he 4), eventual_log_vs_h 1 (by norm_num : (0 : ℝ) < 3) zero_lt_one]
      with n hr hv hg β w hb hb' hw hw'
  have hk := k_pos hr.dim
  have ht := θ_pos hr.dim
  have hv' : 3 * L n ^ 3 ≤ ε ^ 2 * √(h n : ℝ) := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
    rw [mul_pow, mul_pow, sq_sqrt (Nat.cast_nonneg _)]
    linarith only [hv]
  have hvar : θ n * w * √(k n * (q n * β + √(k n))) ≤ ε := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) he.le
    apply le_of_mul_le_mul_right _ (sqrt_pos.mpr (zero_lt_one.trans_le (h_one_le hr.dim)))
    exact (hr.variance_bound hb hb' hw hw').trans hv'
  refine ⟨hvar, le_trans ?_ hvar⟩
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [le_sqrt (by positivity) (by positivity), sq]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le (h_one_le hr.dim))
  apply le_trans (hr.group_bound hb')
  rw [one_mul, pow_one] at hg
  linarith only [mul_le_mul_of_nonneg_left hg hk.le]

end CubeRadius.Scales
