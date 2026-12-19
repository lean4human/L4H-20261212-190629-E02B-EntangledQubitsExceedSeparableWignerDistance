import Target
import BlockPower
import Frame
import Overlap
import Entanglement
import StabNonempty
import WignerDual

open scoped BigOperators ComplexOrder MatrixOrder
open WignerMaximum Matrix

lemma power_distance (m : ℕ) (hm : 1 ≤ m) :
    ((1-(5000/5001:ℝ))/2)/(2601/5001:ℝ)^m ≤ distance (powerR m) := by
  let weight : (Fin (m*2)→PhasePoint)→ℝ := fun α=>(powerR m*tensor (fun k=>phasePoint (α k))).trace.re
  apply distance_of_pairing_bound (powerR m) weight (pow_pos (by norm_num) m)
  · intro α
    exact (Complex.abs_re_le_norm _).trans (phase_power_bound m α)
  · exact zSubgroup_nonempty _
  · intro σ hσ
    have h := stabilizer_overlap m hm σ hσ
    simp only [mul_sub,Finset.sum_sub_distrib,weight]
    rw [frame_pairing _ _ (power_phase_real m),frame_pairing _ _ (power_phase_real m), powerR_trace_self]
    simp only [Complex.one_re]
    linarith

lemma strict_rate : ∃ m : ℕ, 1 ≤ m ∧ separableBound (m*2) < ((1-(5000/5001:ℝ))/2)/(2601/5001:ℝ)^m := by
  let a : ℝ := (1+Real.sqrt 3)/2
  have hs : Real.sqrt (3:ℝ) < 174/100 := by
    have hsq : (Real.sqrt (3:ℝ))^2=3 := Real.sq_sqrt (by norm_num)
    have hn := Real.sqrt_nonneg (3:ℝ)
    by_contra h
    push_neg at h
    nlinarith
  have ha2 : a^2 ≤ 187/100 := by
    dsimp [a]
    have hsq : (Real.sqrt (3:ℝ))^2=3 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hrate : (2601/5001:ℝ)*a^2 < 1 := by nlinarith
  obtain ⟨m,hm⟩ := exists_pow_lt_of_lt_one (by norm_num : 0 < (1-(5000/5001:ℝ))/2) hrate
  have hm1 : 1 ≤ m := by
    by_contra hh
    have hz : m=0 := by omega
    subst m; norm_num at hm
  refine ⟨m,hm1,?_⟩
  have hpos : 0 < (2601/5001:ℝ)^m := pow_pos (by norm_num) _
  have hb : a^(m*2)*(2601/5001:ℝ)^m < (1-(5000/5001:ℝ))/2 := by
    rw [Nat.mul_comm m 2,pow_mul]
    rw [mul_pow] at hm
    simpa [mul_comm] using hm
  change a^(m*2)-1 < _
  apply (lt_div_iff₀ hpos).2
  rw [sub_mul,one_mul]
  exact (sub_lt_self _ hpos).trans hb

theorem wishpool_solution : wishpool_target_prop := by
  obtain ⟨m,hm,hr⟩ := strict_rate
  refine ⟨m*2,by omega,powerR m,⟨powerR_pos m,powerR_trace m⟩,power_entangled m hm,?_⟩
  exact hr.trans_le (power_distance m hm)
