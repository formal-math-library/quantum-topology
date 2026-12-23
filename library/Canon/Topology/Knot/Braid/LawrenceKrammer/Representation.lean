import Canon.Braid.Fork
import Canon.Topology.Knot.Braid.LawrenceKrammer.Fork

open unitInterval

noncomputable section

namespace BraidGroup

/-- Bigelow's configuration: punctures `p₁ < ⋯ < pₙ` in `(-1, 1)` and `d₁, d₂ ∈ ∂D` with negative
imaginary part, `d₁` to the left of `d₂`.
See more: Bigelow, Braid groups are linear, §4, unnumbered.
Catalogue: qt-def-generators-xj-and-y-for-the-presentation-of-1-c. -/
structure LKConfig (n : ℕ) where
  /-- The punctures, on the real axis. -/
  p : Fin n → ℝ
  strictMono_p : StrictMono p
  abs_p_lt : ∀ k, |p k| < 1
  /-- The two basepoints on `∂D`. -/
  d₁ : ℂ
  /-- The two basepoints on `∂D`. -/
  d₂ : ℂ
  norm_d₁ : ‖d₁‖ = 1
  norm_d₂ : ‖d₂‖ = 1
  im_d₁ : d₁.im < 0
  im_d₂ : d₂.im < 0
  re_lt : d₁.re < d₂.re

namespace LKConfig

variable {n : ℕ} (X : LKConfig n)

/-- The puncture set `P = {p₁, …, pₙ} ⊂ ℂ`.
See more: Bigelow, Braid groups are linear, §4, unnumbered.
Catalogue: qt-def-generators-xj-and-y-for-the-presentation-of-1-c. -/
def P : Finset ℂ := Finset.univ.image fun k => (X.p k : ℂ)

/-- `d₁` as a point of `D ∖ P` (it is off the real axis).
See more: Bigelow, Braid groups are linear, §4, unnumbered.
Catalogue: qt-def-generators-xj-and-y-for-the-presentation-of-1-c. -/
def pt₁ : puncturedDisc X.P :=
    ⟨X.d₁, by simp only [Metric.mem_closedBall, dist_zero_right, X.norm_d₁, le_refl], fun h => by
  obtain ⟨k, -, hk⟩ := Finset.mem_image.1 h
  have := congrArg Complex.im hk; simp only [Complex.ofReal_im] at this; linarith [X.im_d₁]⟩

/-- `d₂` as a point of `D ∖ P` (it is off the real axis).
See more: Bigelow, Braid groups are linear, §4, unnumbered.
Catalogue: qt-def-generators-xj-and-y-for-the-presentation-of-1-c. -/
def pt₂ : puncturedDisc X.P :=
    ⟨X.d₂, by simp only [Metric.mem_closedBall, dist_zero_right, X.norm_d₂, le_refl], fun h => by
  obtain ⟨k, -, hk⟩ := Finset.mem_image.1 h
  have := congrArg Complex.im hk; simp only [Complex.ofReal_im] at this; linarith [X.im_d₂]⟩

/-- The basepoint `c₀ = {d₁, d₂}` of `C = UConf₂(D ∖ P)`.
See more: Bigelow, Braid groups are linear, §4, unnumbered.
Catalogue: qt-def-generators-xj-and-y-for-the-presentation-of-1-c. -/
def c₀ : UnorderedConfigTwo (puncturedDisc X.P) :=
  .mk X.pt₁ X.pt₂ fun h => X.re_lt.ne (congrArg (fun z : puncturedDisc X.P => (z : ℂ).re) h)

/-- The class in `π₁(C, c₀)` of the pair loop `{ξ, d₂}`, for a loop `ξ` at `d₁` avoiding `d₂`.
See more: Bigelow, Braid groups are linear, §4, unnumbered.
Catalogue: qt-def-generators-xj-and-y-for-the-presentation-of-1-c. -/
def pointLoopClass (ξ : Path X.pt₁ X.pt₁) (h : ∀ s, ξ s ≠ X.pt₂) :
    FundamentalGroup (UnorderedConfigTwo (puncturedDisc X.P)) X.c₀ :=
  FundamentalGroup.fromPath ⟦⟨pairPathPoint ξ.toContinuousMap X.pt₂ h,
    congrArg (Quot.mk _) (Subtype.ext (Prod.ext ξ.source rfl)),
    congrArg (Quot.mk _) (Subtype.ext (Prod.ext ξ.target rfl))⟩⟧

/-- The class in `π₁(C, c₀)` of `{τ₁, τ₂}`, `τ₁ : d₁ → d₂`, `τ₂ : d₂ → d₁` never meeting.
See more: Bigelow, Braid groups are linear, §4, unnumbered.
Catalogue: qt-def-generators-xj-and-y-for-the-presentation-of-1-c. -/
def exchangeLoopClass (τ₁ : Path X.pt₁ X.pt₂) (τ₂ : Path X.pt₂ X.pt₁) (h : ∀ s, τ₁ s ≠ τ₂ s) :
    FundamentalGroup (UnorderedConfigTwo (puncturedDisc X.P)) X.c₀ :=
  FundamentalGroup.fromPath ⟦⟨pairPath τ₁.toContinuousMap τ₂.toContinuousMap h,
    congrArg (Quot.mk _) (Subtype.ext (Prod.ext τ₁.source τ₂.source)),
    Quot.sound (Prod.ext τ₂.target.symm τ₁.target.symm)⟩⟧

/-- `ξ` passes once counterclockwise around `pⱼ`: it stays in `{Im < 0} ∪ B(pⱼ, r)`, a ball holding
no other puncture, and `φ{ξ, d₂} = q` (the region makes the class a power of the lasso, `φ` the
first power).
See more: Bigelow, Braid groups are linear, §4, unnumbered.
Catalogue: qt-def-generators-xj-and-y-for-the-presentation-of-1-c. -/
def IsPunctureLoop (j : Fin n) (ξ : Path X.pt₁ X.pt₁) (h : ∀ s, ξ s ≠ X.pt₂) : Prop :=
  (∃ r > 0, (∀ k, k ≠ j → r ≤ |X.p k - X.p j|) ∧
    ∀ s, ((ξ s : ℂ)).im < 0 ∨ ‖(ξ s : ℂ) - X.p j‖ < r) ∧
  windingHom X.P X.c₀ (X.pointLoopClass ξ h) = LKMonomial.q

/-- The arcs `τ₁`, `τ₂` exchange the base points counterclockwise: both stay in the open lower
half plane, the loop that runs along `τ₁` and then `τ₂` is injective on `[0, 1)`, so it is a
simple closed curve, and the winding homomorphism sends the pair loop `{τ₁, τ₂}` to `t`.  The
half plane fixes on which side of the punctures the curve lies and the value `t` fixes its
direction; that it encloses no puncture is then automatic and is not a separate clause.
See more: Bigelow, Braid groups are linear, §4, unnumbered.
Catalogue: qt-def-generators-xj-and-y-for-the-presentation-of-1-c. -/
def IsExchangeArcs (τ₁ : Path X.pt₁ X.pt₂) (τ₂ : Path X.pt₂ X.pt₁) (h : ∀ s, τ₁ s ≠ τ₂ s) :
    Prop :=
  ((∀ s, ((τ₁ s : ℂ)).im < 0 ∧ ((τ₂ s : ℂ)).im < 0) ∧ Set.InjOn (τ₁.trans τ₂) (Set.Iio 1)) ∧
  windingHom X.P X.c₀ (X.exchangeLoopClass τ₁ τ₂ h) = LKMonomial.t

/-- The generating set `G = {x₁, …, xₙ, y}` of `π₁(C, c₀)`. Our decision, where the print leaves
the route open: `x_j` is the class of a lasso at `d₁` through `{Im < 0} ∪ B(pⱼ, r)`, `y` that of
an exchange `{τ₁, τ₂}` inside `{Im < 0}`, their orientations fixed by `φ(x_j) = q`, `φ(y) = t`.
The print composes arcs from left to right; Mathlib's `π₁` has `[α] * [β] = [β.trans α]`, so the
printed word `x_j x_k` is the product `x_k * x_j` here. Each of the two kinds of loop gives one
class for each index, so `G` has `n + 1` elements.
See more: Bigelow, Braid groups are linear, §4, unnumbered.
Catalogue: qt-def-generators-xj-and-y-for-the-presentation-of-1-c. -/
def generators : Set (FundamentalGroup (UnorderedConfigTwo (puncturedDisc X.P)) X.c₀) :=
  {g | (∃ j ξ h, X.IsPunctureLoop j ξ h ∧ g = X.pointLoopClass ξ h) ∨
    ∃ τ₁ τ₂ h, X.IsExchangeArcs τ₁ τ₂ h ∧ g = X.exchangeLoopClass τ₁ τ₂ h}

end LKConfig

/-- `F` is a standard fork `F_{j,k}` (`j < k`) of Bigelow's configuration `X` (closed unit disc,
punctures `p₁ < ⋯ < pₙ` in `(-1, 1)`, base points below the real axis): a fork of the closed unit
disc with respect to the punctures and the base point `d₁` that lies in the closed lower half
plane and whose tine edge ends at `p_j` and `p_k`. A fork meets the punctures exactly in the two
ends of its tine edge, so the last condition reads `F ∩ P = {p_j, p_k}`. The indices start at
`0`: `j` and `k` are the source's `j - 1` and `k - 1`. Not claimed: that `(j, k)` determines the
fork up to isotopy.
See more: Bigelow, Braid groups are linear, §4, unnumbered (prose, p. 11-12).
Catalogue: qt-def-standard-fork-forks-and-noodles-basis-of-the-lawrence-kramme. -/
def Fork.IsStandard {n : ℕ} (X : LKConfig n)
    (F : Braid.Fork (Metric.closedBall (0 : ℂ) 1) X.P X.d₁) (j k : Fin n) : Prop :=
  j < k ∧ F.carrier ∩ (X.P : Set ℂ) = {(X.p j : ℂ), (X.p k : ℂ)} ∧ ∀ x ∈ F.carrier, x.im ≤ 0

end BraidGroup

end
