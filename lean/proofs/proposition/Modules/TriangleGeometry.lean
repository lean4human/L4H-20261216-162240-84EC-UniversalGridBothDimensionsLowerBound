import Target
import Mathlib.Tactic

namespace GridDimensions

def orientation (p q r : Pt45) : ℝ :=
  (q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0)

theorem orientation_flip (p q r : Pt45) :
    orientation q p r = -orientation p q r := by unfold orientation; ring

theorem orientation_segment {p q a b x : Pt45} {s t : ℝ} (hst : s+t=1)
    (h : s • a + t • b = x) :
    orientation p q x = s * orientation p q a + t * orientation p q b := by
  have h₀ : s * a 0 + t * b 0 = x 0 := congrArg (fun y : Pt45 => y 0) h
  have h₁ : s * a 1 + t * b 1 = x 1 := congrArg (fun y : Pt45 => y 1) h
  unfold orientation
  rw [← h₀, ← h₁]
  linear_combination (p 0 * (q 1 - p 1) - p 1 * (q 0 - p 0)) * (-hst)

theorem orientation_vanishes {p q x : Pt45} (hx : x ∈ segment ℝ p q) :
    orientation p q x = 0 := by
  obtain ⟨s,t,hs,ht,hst,hx⟩ := hx
  rw [orientation_segment hst hx]
  simp [orientation, mul_comm]

theorem separate_of_same_side {p q a b x : Pt45}
    (h : 0 < orientation p q a * orientation p q b)
    (hx : x ∈ segment ℝ a b) : orientation p q x ≠ 0 := by
  obtain ⟨s,t,hs,ht,hst,hx⟩ := hx
  rw [orientation_segment hst hx]
  have hpos : 0 < s ∨ 0 < t := by
    rcases lt_or_eq_of_le hs with hn | hn
    · exact Or.inl hn
    · right
      linarith only [hn, hst]
  rcases mul_pos_iff.mp h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · apply ne_of_gt
    rcases hpos with h' | h'
    · exact add_pos_of_pos_of_nonneg (mul_pos h' h₁) (mul_nonneg ht h₂.le)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hs h₁.le) (mul_pos h' h₂)
  · apply ne_of_lt
    rcases hpos with h' | h'
    · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg h' h₁)
        (mul_nonpos_of_nonneg_of_nonpos ht h₂.le)
    · exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos hs h₁.le)
        (mul_neg_of_pos_of_neg h' h₂)

theorem only_shared_endpoint {p q r x : Pt45} (h : orientation p q r ≠ 0)
    (hx : x ∈ segment ℝ p q) (hx' : x ∈ segment ℝ p r) : x = p := by
  obtain ⟨s,t,hs,ht,hst,he⟩ := hx'
  have hz := orientation_vanishes hx
  rw [orientation_segment hst he, show orientation p q p = 0 by simp [orientation],
    mul_zero, zero_add, mul_eq_zero] at hz
  have ht' := hz.resolve_right h
  have hs' : s = 1 := by linarith only [ht', hst]
  rw [ht', hs', zero_smul, one_smul, add_zero] at he
  exact he.symm

end GridDimensions
