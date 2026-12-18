module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/- Reduction for any pivotal-power function satisfying the elementary voting identities.
   The finite geometric certificates are checked separately in Python. -/
@[expose] public section
namespace Splitting

def total (w : ℕ → ℕ) (s : Finset ℕ) := ∑ i ∈ s, w i
def count (m a t : ℕ) := min (m + 1) (min (min t a) (m + a + 1 - t))

structure Model (w : ℕ → ℕ) (P : ℕ → Finset ℕ → ℕ → ℝ) : Prop where
  positive : ∀ i, 0 < w i
  nonneg : ∀ m s t, 0 ≤ P m s t
  dual : ∀ m s t, 1 ≤ t → t ≤ m + total w s →
    P m s t = P m s (m + total w s + 1 - t)
  last : ∀ (m : ℕ) (s : Finset ℕ) (t : ℕ), s.Nonempty → 1 ≤ t → t ≤ m →
    ((m : ℝ) + s.card) * P m s t =
      (m : ℝ) * P (m - 1) s t + ∑ i ∈ s, P m (s.erase i) t

theorem deletion (w : ℕ → ℕ) (s : Finset ℕ) (t : ℕ) (ha : 0 < total w s) :
    s.card * min t (total w s) ≤
      (∑ i ∈ s, min t (total w (s.erase i))) + min t (total w s) := by
  let a := total w s
  let x := min t a
  have hx : x ≤ a := min_le_right _ _
  have ht : x ≤ t := min_le_left _ _
  have step : ∀ i ∈ s, a * x ≤ a * min t (total w (s.erase i)) + w i * x := by
    intro i hi
    have H : total w (s.erase i) + w i = a := Finset.sum_erase_add _ _ hi
    rcases le_total t (total w (s.erase i)) with h | h
    · rw [min_eq_left h]
      exact le_trans (Nat.mul_le_mul_left _ ht) (Nat.le_add_right _ _)
    · rw [min_eq_right h]
      calc
        a * x = total w (s.erase i) * x + w i * x := by rw [← Nat.add_mul, H]
        _ ≤ _ := Nat.add_le_add_right (by rw [Nat.mul_comm a]; exact Nat.mul_le_mul_left _ hx) _
  have L := Finset.sum_le_sum step
  rw [Finset.sum_const, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul] at L
  change s.card * (a * x) ≤ a * _ + a * x at L
  apply Nat.le_of_mul_le_mul_left _ ha
  rw [Nat.mul_add, Nat.mul_left_comm (total w s) s.card]
  exact L

private theorem unit_step {m x y : ℝ} (hm : 1 ≤ m) (hx : 0 ≤ x)
    (hy : x ≤ (2*m-1)*y) : (m+1)*x ≤ (2*m+1)*m*y := by
  apply le_of_mul_le_mul_left _ (show 0 < 2*m-1 by linarith)
  have L := mul_le_mul_of_nonneg_left hy (show 0 ≤ (2*m+1)*m by positivity)
  linarith only [L, hx]

theorem reduction {w : ℕ → ℕ} {P : ℕ → Finset ℕ → ℕ → ℝ} (H : Model w P) (R : ℕ)
    (band : ∀ (m : ℕ) (s : Finset ℕ) (t : ℕ), s.card ≤ R → m+1 ≤ t → t ≤ total w s →
      (m : ℝ)+1 ≤ (2*m+1)*P m s t) (m : ℕ) (s : Finset ℕ) (t : ℕ)
    (hr : s.card ≤ R) (ht : 1 ≤ t) (hv : t ≤ m + total w s) :
    (count m (total w s) t : ℝ) ≤ (2*m+1)*P m s t := by
  suffices B : ∀ (N m : ℕ) (s : Finset ℕ), m + s.card = N → ∀ t, s.card ≤ R →
      1 ≤ t → t ≤ m + total w s →
      (count m (total w s) t : ℝ) ≤ (2*m+1)*P m s t by
    exact B _ m s rfl t hr ht hv
  clear hr ht hv m s t
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro m s hs t hr ht hv
    by_cases he : s.Nonempty
    · obtain ⟨i,hi⟩ := id he
      have ha : 0 < total w s := by
        unfold total
        rw [← Finset.sum_erase_add s w hi]
        exact Nat.add_pos_right _ (H.positive i)
      have low : ∀ q : ℕ, 1 ≤ q → q ≤ m →
          (min q (total w s) : ℕ) ≤ (2*(m:ℝ)+1)*P m s q := by
        intro q hq hqm
        have hm : 1 ≤ m := by omega
        have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
        have unit := ih (m-1+s.card) (by omega) (m-1) s rfl q hr hq (by omega)
        rw [show count (m-1) (total w s) q = min q (total w s) by unfold count; omega,
            Nat.cast_sub hm, Nat.cast_one, show 2*((m:ℝ)-1)+1 = 2*m-1 by ring] at unit
        have U := unit_step hm' (by positivity) unit
        have small : ∀ j ∈ s, (min q (total w (s.erase j)) : ℕ) ≤
            (2*(m:ℝ)+1)*P m (s.erase j) q := by
          intro j hj
          have hc := Finset.card_erase_of_mem hj
          have hp := Finset.card_pos.mpr he
          have J := ih (m+(s.erase j).card) (by omega) m (s.erase j) rfl q
            (by omega) hq (by omega)
          rwa [show count m (total w (s.erase j)) q = min q (total w (s.erase j))
            by unfold count; omega] at J
        have J := Finset.sum_le_sum small
        rw [← Finset.mul_sum] at J
        have E : (s.card : ℝ) * ↑(min q (total w s)) ≤
            (∑ j ∈ s, (min q (total w (s.erase j)) : ℝ)) + ↑(min q (total w s)) := by
          exact_mod_cast deletion w s q ha
        simp only [Nat.cast_min] at J E U ⊢
        have L := congrArg (fun z : ℝ => (2*(m:ℝ)+1)*z) (H.last m s q he hq hqm)
        apply le_of_mul_le_mul_left _ (show 0 < (m:ℝ)+s.card by positivity)
        linarith only [U,E,J,L]
      by_cases h : t ≤ m
      · rw [show count m (total w s) t = min t (total w s) by unfold count; omega]
        exact low t ht h
      by_cases b : t ≤ total w s
      · rw [show count m (total w s) t = m+1 by unfold count; omega,
            Nat.cast_add, Nat.cast_one]
        exact band m s t hr (by omega) b
      · rw [H.dual m s t ht hv, show count m (total w s) t =
            min (m+total w s+1-t) (total w s) by unfold count; omega]
        exact low _ (by omega) (by omega)
    · have h0 : total w s = 0 := by simp [total, Finset.not_nonempty_iff_eq_empty.mp he]
      rw [h0, show count m 0 t = 0 by unfold count; omega, Nat.cast_zero]
      exact mul_nonneg (by positivity) (H.nonneg m s t)
end Splitting

namespace Splitting

/-- A lower bound on every mixed term extends to the product of means.
    I indexes slots, V vertices, J summands after polarization. -/
theorem mixture {I J V : Type} [Fintype I] [Fintype J] [Fintype V]
    (p : V → ℝ) (hp : ∀ v, 0 ≤ p v) (hs : ∑ v, p v = 1)
    (c : J → ℝ) (f : J → I → V → ℝ) (L : ℝ)
    (h : ∀ u : I → V, L ≤ ∑ j, c j * ∏ i, f j i (u i)) :
    L ≤ ∑ j, c j * ∏ i, ∑ v, p v * f j i v := by
  classical
  have mass : (∑ u : I → V, ∏ i, p (u i)) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : I) (v : V) => p v)]
    simp [hs]
  calc
    L = ∑ u : I → V, (∏ i, p (u i)) * L := by
      rw [← Finset.sum_mul, mass, one_mul]
    _ ≤ ∑ u : I → V, (∏ i, p (u i)) * (∑ j, c j * ∏ i, f j i (u i)) :=
      Finset.sum_le_sum fun u _ =>
        mul_le_mul_of_nonneg_left (h u) (Finset.prod_nonneg fun i _ => hp _)
    _ = _ := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Fintype.prod_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.prod_mul_distrib, mul_left_comm]

end Splitting

namespace Splitting

/-- Move s strategic unit identities to the ordinary unit pool.  The
    power v of any one such voter is unchanged by the relabeling. -/
theorem extraUnits (m b s t : ℕ) (v : ℝ) (hv : 0 ≤ v)
    (bound : ((↑(m+s+count (m+s) b t) : ℝ) * v ≤ 1)) :
    (↑(count m (b+s) t) : ℝ) ≤
      ((m:ℝ) + ↑(count m (b+s) t)) * (1 - (m:ℝ)*v) := by
  have cmp : m + count m (b+s) t ≤ m+s + count (m+s) b t := by
    unfold count
    omega
  have cmp' : (m:ℝ) + ↑(count m (b+s) t) ≤ ↑(m+s+count (m+s) b t) := by
    exact_mod_cast cmp
  have h := le_trans (mul_le_mul_of_nonneg_right cmp' hv) bound
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) m)]

/-- Combine the band, low-quota and plateau estimates for the power of
    one unit voter. All three are hypotheses, with reversal symmetry. -/
theorem regions (m a t : ℕ) (ht : 1 ≤ t) (hw : t ≤ m+a)
    (v : ℕ → ℝ)
    (dual : v t = v (m+a+1-t))
    (band : ∀ q : ℕ, m+1 ≤ q → q ≤ a → (↑(m+(m+1)) : ℝ)*v q ≤ 1)
    (low : ∀ q : ℕ, 1 ≤ q → q ≤ m → q ≤ a → (↑(m+q) : ℝ)*v q ≤ 1)
    (plateau : ∀ q : ℕ, a < q → q ≤ m → (↑(m+a) : ℝ)*v q ≤ 1) :
    (↑(m+count m a t) : ℝ)*v t ≤ 1 := by
  have go : ∀ q : ℕ, 1 ≤ q → q ≤ m+a → q ≤ m+a+1-q →
      (↑(m+count m a q) : ℝ)*v q ≤ 1 := by
    intro q hq hvalid hsmall
    by_cases h : q ≤ m
    · by_cases k : q ≤ a
      · rw [show count m a q = q by unfold count; omega]
        exact low q hq h k
      · rw [show count m a q = a by unfold count; omega]
        exact plateau q (by omega) h
    · rw [show count m a q = m+1 by unfold count; omega]
      exact band q (by omega) (by omega)
  by_cases mid : t ≤ m+a+1-t
  · exact go t ht hw mid
  · rw [dual, show count m a t = count m a (m+a+1-t) by unfold count; omega]
    exact go _ (by omega) (by omega) (by omega)
end Splitting
