import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The leading-coefficient obstruction for arbitrary real polynomials, in the
closed-left-half-plane convention. This file does not formalize random graphs. -/

open Polynomial
namespace BrownCameron

def OK (p : ℝ[X]) : Prop := 0 ≤ p.coeff 0 ∧ 0 ≤ p.coeff 1 ∧
  p.coeff 0 * p.coeff 3 ≤ p.coeff 1 * p.coeff 2

private theorem ok_mul {p s : ℝ[X]} (hp : OK p) (hs : OK s) : OK (p*s) := by
  rcases hp with ⟨a,b,c⟩
  rcases hs with ⟨d,e,f⟩
  unfold OK
  have conv (n : ℕ) : (p*s).coeff n = ∑ j ∈ Finset.range n.succ, p.coeff j * s.coeff (n-j) :=
    (coeff_mul p s n).trans (Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => p.coeff i * s.coeff j) n)
  simp only [conv,
    Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num only [Nat.reduceSub, Nat.reduceAdd, Nat.sub_zero]
  refine ⟨by positivity, by positivity, ?_⟩
  nlinarith only [mul_nonneg (sub_nonneg.mpr c) (sq_nonneg (s.coeff 0)),
    mul_nonneg (sub_nonneg.mpr f) (sq_nonneg (p.coeff 0)),
    mul_nonneg (sq_nonneg (p.coeff 1)) (mul_nonneg d e),
    mul_nonneg (sq_nonneg (s.coeff 1)) (mul_nonneg a b)]

private theorem lin_ok (u : ℝ) (hu : 0 ≤ u) : OK ((X+C u : ℝ[X]).reverse) := by
  have hd : (X + C u : ℝ[X]).natDegree = 1 := by compute_degree; norm_num
  simp only [OK, coeff_reverse, hd]
  change 0 ≤ (X + C u).coeff 1 ∧ 0 ≤ (X + C u).coeff 0 ∧
    (X + C u).coeff 1 * (X + C u).coeff 3 ≤ (X + C u).coeff 0 * (X + C u).coeff 2
  norm_num [coeff_add, coeff_X, coeff_C, hu]

private theorem quad_ok (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    OK ((X^2+C u*X+C v : ℝ[X]).reverse) := by
  let g : ℝ[X] := X^2+C u*X+C v
  have hd : g.natDegree = 2 := by dsimp [g]; compute_degree <;> norm_num
  change OK g.reverse
  simp only [OK, coeff_reverse, hd]
  change 0 ≤ g.coeff 2 ∧ 0 ≤ g.coeff 1 ∧ g.coeff 2 * g.coeff 3 ≤ g.coeff 1 * g.coeff 0
  norm_num [g, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, hu, mul_nonneg hu hv]

private theorem stable_ok (p : ℝ[X]) (lead : 0 < p.leadingCoeff)
    (stable : ∀ z : ℂ, aeval z p = 0 → z.re ≤ 0) : OK p.reverse := by
  by_cases hd : p.natDegree = 0
  · obtain ⟨r, rfl⟩ : ∃ r, p = C r := ⟨_, eq_C_of_natDegree_eq_zero hd⟩
    simpa [OK, coeff_C] using lead.le
  have hp : p ≠ 0 := by intro h; simp [h] at lead
  obtain ⟨z,hz⟩ : ∃ z : ℂ, aeval z p = 0 :=
    IsAlgClosed.exists_aeval_eq_zero _ p (by rw [degree_eq_natDegree hp]; exact_mod_cast hd)
  have hz' := stable z hz
  have step (g : ℝ[X]) (hm : g.Monic) (hgd : 0 < g.natDegree)
      (hg : OK g.reverse) (div : g ∣ p) : OK p.reverse := by
    obtain ⟨s, heq⟩ := div
    have hs : s ≠ 0 := by intro h; simp [h] at heq; contradiction
    have deg : s.natDegree < p.natDegree := by rw [heq, natDegree_mul hm.ne_zero hs]; omega
    have pos : 0 < s.leadingCoeff := by simpa [heq, hm.leadingCoeff] using lead
    have st : ∀ w : ℂ, aeval w s = 0 → w.re ≤ 0 := by
      intro w hw; apply stable; simp [heq, hw]
    rw [heq, reverse_mul_of_domain]
    exact ok_mul hg (stable_ok s pos st)
  by_cases hi : z.im = 0
  · have he : (↑z.re : ℂ) = z := by simpa [hi] using Complex.re_add_im z
    have hr : p.eval z.re = 0 := by
      have h : (aeval (↑z.re : ℂ)) p = 0 := he.symm ▸ hz
      exact Complex.ofReal_eq_zero.mp ((aeval_ofReal (K := ℂ) p z.re).symm.trans h)
    apply step (X + C (-z.re)) (by simpa [sub_eq_add_neg] using monic_X_sub_C z.re)
      (by rw [show (X + C (-z.re) : ℝ[X]).natDegree = 1 by compute_degree; norm_num]; decide)
      (lin_ok _ (by linarith))
    simpa [sub_eq_add_neg] using (dvd_iff_isRoot.mpr hr : X - C z.re ∣ p)
  · apply step (X^2 + C (-(2*z.re))*X + C (‖z‖^2)) (by monicity <;> norm_num)
      (by rw [show (X^2 + C (-(2*z.re))*X + C (‖z‖^2) : ℝ[X]).natDegree = 2 by compute_degree <;> norm_num]; decide)
      (quad_ok _ _ (by linarith) (sq_nonneg _))
    simpa [sub_eq_add_neg] using p.quadratic_dvd_of_aeval_eq_zero_im_ne_zero hz hi
termination_by p.natDegree
decreasing_by assumption

theorem positive_real_root_of_minor (p : ℝ[X]) (lead : 0 < p.leadingCoeff)
    (deg : 3 ≤ p.natDegree)
    (bad : p.coeff (p.natDegree-1) * p.coeff (p.natDegree-2) <
      p.leadingCoeff * p.coeff (p.natDegree-3)) : ∃ z : ℂ, aeval z p = 0 ∧ 0 < z.re := by
  by_contra! h
  have m := (stable_ok p lead h).2.2
  rw [coeff_zero_reverse, coeff_reverse, coeff_reverse, coeff_reverse,
    revAt_le (by omega : 3 ≤ p.natDegree), revAt_le (by omega : 1 ≤ p.natDegree),
    revAt_le (by omega : 2 ≤ p.natDegree)] at m
  exact (not_lt_of_ge m) bad

#print axioms BrownCameron.positive_real_root_of_minor

section Graph
variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

def countIndep (j : ℕ) : ℕ := (G.indepSetFinset j).card

noncomputable def independencePoly : ℝ[X] :=
  ∑ j ∈ Finset.range (G.indepNum+1), monomial j (countIndep G j : ℝ)

private theorem coeff_independencePoly {j : ℕ} (h : j ≤ G.indepNum) :
    (independencePoly G).coeff j = countIndep G j := by
  classical
  simp [independencePoly, finsetSum_coeff, coeff_monomial, Nat.lt_succ_of_le h]

theorem graph_obstruction (h : 3 ≤ G.indepNum)
    (bad : countIndep G (G.indepNum-1) * countIndep G (G.indepNum-2) <
      countIndep G (G.indepNum-3)) :
    ∃ z : ℂ, aeval z (independencePoly G) = 0 ∧ 0 < z.re := by
  classical
  obtain ⟨s,hs⟩ := G.exists_isNIndepSet_indepNum
  have hc : 0 < countIndep G G.indepNum :=
    Finset.card_pos.mpr ⟨s, SimpleGraph.mem_indepSetFinset_iff.mpr hs⟩
  have hp : 0 < (independencePoly G).coeff G.indepNum := by
    rw [coeff_independencePoly _ le_rfl]; exact_mod_cast hc
  have hd : (independencePoly G).natDegree = G.indepNum := by
    apply le_antisymm _ (le_natDegree_of_ne_zero hp.ne')
    unfold independencePoly
    apply natDegree_sum_le_of_forall_le
    intro j hj
    exact (natDegree_monomial_le _).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  have lead : (independencePoly G).leadingCoeff = countIndep G G.indepNum := by
    rw [leadingCoeff, hd, coeff_independencePoly _ le_rfl]
  apply positive_real_root_of_minor
  · rw [lead]; exact_mod_cast hc
  · simpa [hd] using h
  · rw [hd, lead, coeff_independencePoly _ (Nat.sub_le ..), coeff_independencePoly _ (Nat.sub_le ..),
      coeff_independencePoly _ (Nat.sub_le ..)]
    exact_mod_cast bad.trans_le (Nat.le_mul_of_pos_left _ hc)

#print axioms BrownCameron.graph_obstruction
end Graph
end BrownCameron
