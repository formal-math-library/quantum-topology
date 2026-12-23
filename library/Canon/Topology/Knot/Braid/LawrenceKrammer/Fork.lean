import Canon.Topology.Knot.Braid.Group
import Mathlib.Algebra.Group.Equiv.Opposite
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Group.Subgroup.ZPowers.Lemmas
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting

open unitInterval

noncomputable section

namespace BraidGroup

/-- The free abelian group on `q, t`, written multiplicatively: `q ^ a * t ^ b = ofAdd (a, b)`.
See more: Bigelow, Braid groups are linear, §1.1, unnumbered.
Catalogue: qt-def-the-covering-space-c-and-the-laurent-ring. -/
abbrev LKMonomial : Type := Multiplicative (ℤ × ℤ)

/-- The generator `q = ofAdd (1, 0)` of the deck group of `C̃`.
See more: Bigelow, Braid groups are linear, §1.1, unnumbered.
Catalogue: qt-def-the-covering-space-c-and-the-laurent-ring. -/
def LKMonomial.q : LKMonomial := Multiplicative.ofAdd (1, 0)

/-- The generator `t = ofAdd (0, 1)` of the deck group of `C̃`.
See more: Bigelow, Braid groups are linear, §1.1, unnumbered.
Catalogue: qt-def-the-covering-space-c-and-the-laurent-ring. -/
def LKMonomial.t : LKMonomial := Multiplicative.ofAdd (0, 1)

/-- The ring `Λ = ℤ[q^{±1}, t^{±1}]`, the integral group ring of the deck group `⟨q, t⟩`.
See more: Bigelow, Braid groups are linear, §1.1, unnumbered.
Catalogue: qt-def-the-covering-space-c-and-the-laurent-ring. -/
abbrev LKRing : Type := MonoidAlgebra ℤ LKMonomial

/-- The identification `2πi ℤ ≃ ℤ` of the deck group of `exp : ℂ → ℂ ∖ {0}` with `ℤ`.
An auxiliary device, not printed in the source.
See more: Bigelow, Braid groups are linear, §1.1, unnumbered.
Catalogue: qt-def-the-homomorphism-from-1-c-to-the-free-abelian-group-on-q-t. -/
noncomputable def twoPiIMultiplesEquiv : AddSubgroup.zmultiples (2 * Real.pi * Complex.I) ≃+ ℤ :=
  ((AddMonoidHom.ofInjective (f := zmultiplesHom ℂ (2 * Real.pi * Complex.I)) fun ⦃m n⦄ h => by
      simp only [zmultiplesHom_apply] at h
      exact smul_left_injective ℤ (mul_ne_zero (mul_ne_zero two_ne_zero
        (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)) Complex.I_ne_zero) h).trans
    (AddEquiv.addSubgroupCongr (AddSubgroup.range_zmultiplesHom _))).symm

/-- The degree (winding number about `0`) of a loop in `ℂ ∖ {0}` based at `w`: lift through
`exp` from `log w`; the endpoint differs by `2πi n`, and the degree is `n`.
This is only the winding-number ingredient of `φ`, the degree about `0` of a loop in `ℂ ∖ {0}`,
equal to `(1/2πi) ∮ dz/z`; `φ` itself, where `a` and `b` are assembled, is `windingHom`.
The start of the lift is immaterial: a loop at `w` that has a continuous lift `Γ` through `exp`
with `Γ 1 = Γ 0 + 2πi m` has degree `m`; so a circle about `0` run once counterclockwise has
degree `+1`, and the reverse of a loop has the opposite degree.  For a loop `γ` whose extension
to `ℝ` is differentiable with continuous derivative at every point of `(0, 1)` off a finite set,
with derivative interval-integrable on `0..1`, the degree is the integer
`(1/2πi) ∫ t in 0..1, γ'(t) / γ(t)`, the source's `(1/2πi) ∫ dz/z`; the degree is a
homomorphism to the multiplicative group of the integers, the free abelian group on one letter.
See more: Bigelow, Braid groups are linear, §1.1, unnumbered.
Catalogue: qt-def-the-homomorphism-from-1-c-to-the-free-abelian-group-on-q-t. -/
noncomputable def loopDegree (w : {z : ℂ // z ≠ 0}) :
    FundamentalGroup {z : ℂ // z ≠ 0} w →* Multiplicative ℤ :=
  (AddEquiv.toMultiplicative twoPiIMultiplesEquiv).toMonoidHom.comp <|
    MulOpposite.opMulEquiv.symm.toMonoidHom.comp <|
      Complex.isAddQuotientCoveringMap_exp.fundamentalGroupToMulOpposite
        ⟨Complex.log w, Set.mem_preimage.2 (Set.mem_singleton_iff.2
          (Subtype.ext (Complex.exp_log w.2)))⟩

/-- A continuous swap-invariant function of ordered pairs of distinct points, as a map on `C`.
An auxiliary device, not printed in the source.
See more: Bigelow, Braid groups are linear, §1.1, unnumbered.
Catalogue: qt-def-the-homomorphism-from-1-c-to-the-free-abelian-group-on-q-t. -/
def _root_.UnorderedConfigTwo.lift {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : {p : X × X // p.1 ≠ p.2} → Y) (hf : Continuous f)
    (hs : ∀ a b : {p : X × X // p.1 ≠ p.2}, b.1 = a.1.swap → f a = f b) :
    C(UnorderedConfigTwo X, Y) :=
  ⟨Quot.lift f hs, continuous_quot_lift hs hf⟩

/-- `{x, y} ↦ ∏_{p ∈ P} (x - p)(y - p)` on the pairs of points of `D ∖ P`; its loop degree is the
source's exponent `a` of `q`.
An auxiliary map, not printed in the source.
See more: Bigelow, Braid groups are linear, §1.1, unnumbered.
Catalogue: qt-def-the-homomorphism-from-1-c-to-the-free-abelian-group-on-q-t. -/
noncomputable def punctureProduct {D : Set ℂ} (P : Finset ℂ) :
    C(UnorderedConfigTwo ↥(D \ (P : Set ℂ)), {z : ℂ // z ≠ 0}) :=
  UnorderedConfigTwo.lift
    (fun c => ⟨∏ p ∈ P, ((c.1.1 : ℂ) - p) * ((c.1.2 : ℂ) - p), Finset.prod_ne_zero_iff.2
      fun p hp => mul_ne_zero
        (sub_ne_zero.2 fun h => c.1.1.2.2 (Finset.mem_coe.2 (h ▸ hp)))
        (sub_ne_zero.2 fun h => c.1.2.2.2 (Finset.mem_coe.2 (h ▸ hp)))⟩)
    ((continuous_finsetProd _ fun _ _ => by fun_prop).subtype_mk _)
    fun a b h => Subtype.ext <| by
      simp only [h, Prod.fst_swap, Prod.snd_swap]
      exact Finset.prod_congr rfl fun _ _ => mul_comm _ _

/-- `{x, y} ↦ (x - y)²` on the pairs of points of `D ∖ P`; its loop degree is the source's
exponent `b` of `t`.
An auxiliary map, not printed in the source.
See more: Bigelow, Braid groups are linear, §1.1, unnumbered.
Catalogue: qt-def-the-homomorphism-from-1-c-to-the-free-abelian-group-on-q-t. -/
noncomputable def discriminant {D : Set ℂ} (P : Finset ℂ) :
    C(UnorderedConfigTwo ↥(D \ (P : Set ℂ)), {z : ℂ // z ≠ 0}) :=
  UnorderedConfigTwo.lift
    (fun c => ⟨((c.1.1 : ℂ) - c.1.2) ^ 2,
      pow_ne_zero 2 (sub_ne_zero.2 fun h => c.2 (Subtype.ext h))⟩)
    (by fun_prop) fun a b h => Subtype.ext <| by simp only [h, Prod.fst_swap, Prod.snd_swap]; ring

/-- Bigelow's `φ : π₁(C, c₀) → ⟨q, t⟩`, `φ[α] = q^a t^b`, for the space `C` of unordered pairs of
points of `D ∖ P`: `a` is the total winding of the two points about the punctures and `b` twice
their mutual winding, as loop degrees of the two maps above.
Wider than the source: `D` is any subset of the complex plane, `P` any `Finset ℂ` and `c₀` any
basepoint; the source has an oriented disc `D`, `P` interior to it and `c₀ = {d₁, d₂} ⊂ ∂D`.
See more: Bigelow, Braid groups are linear, §1.1, unnumbered.
Catalogue: qt-def-the-homomorphism-from-1-c-to-the-free-abelian-group-on-q-t. -/
noncomputable def windingHom {D : Set ℂ} (P : Finset ℂ)
    (c₀ : UnorderedConfigTwo ↥(D \ (P : Set ℂ))) :
    FundamentalGroup (UnorderedConfigTwo ↥(D \ (P : Set ℂ))) c₀ →* LKMonomial :=
  (MulEquiv.prodMultiplicative ℤ ℤ).symm.toMonoidHom.comp <| MonoidHom.prod
    ((loopDegree _).comp (FundamentalGroup.map (punctureProduct P) c₀))
    ((loopDegree _).comp (FundamentalGroup.map (discriminant P) c₀))

/-- The arc `{α, β}(s) = {α(s), β(s)}` in `C`, for arcs `α, β` in `D ∖ P` that never meet.
See more: Bigelow, Braid groups are linear, §1.3, unnumbered.
Catalogue: qt-not-notation-and-y-for-arcs-in-c. -/
def pairPath {D : Set ℂ} {P : Finset ℂ} (α β : C(I, ↥(D \ (P : Set ℂ))))
    (h : ∀ s, α s ≠ β s) : C(I, UnorderedConfigTwo ↥(D \ (P : Set ℂ))) :=
  ⟨fun s => .mk (α s) (β s) (h s), continuous_quot_mk.comp
    ((α.continuous.prodMk β.continuous).subtype_mk _)⟩

/-- The arc `{α, y}(s) = {α(s), y}` (also written `{y, α}`) for `α` avoiding `y`.
See more: Bigelow, Braid groups are linear, §1.3, unnumbered.
Catalogue: qt-not-notation-and-y-for-arcs-in-c. -/
def pairPathPoint {D : Set ℂ} {P : Finset ℂ} (α : C(I, ↥(D \ (P : Set ℂ))))
    (y : ↥(D \ (P : Set ℂ))) (h : ∀ s, α s ≠ y) : C(I, UnorderedConfigTwo ↥(D \ (P : Set ℂ))) :=
  pairPath α (.const I y) h

/-- A noodle: an embedded arc in `D ∖ P` from `d₁` to `d₂`, points of `∂D`.
See more: Bigelow, Braid groups are linear, §2, unnumbered.
Catalogue: qt-def-noodle-krammer-bigelow. -/
structure Noodle (P : Finset ℂ) (d₁ d₂ : ℂ) where
  /-- The arc from `d₁` to `d₂`. -/
  arc : Path d₁ d₂
  arc_injective : Function.Injective arc
  arc_mem : ∀ s, arc s ∈ puncturedDisc P
  norm_d₁ : ‖d₁‖ = 1
  norm_d₂ : ‖d₂‖ = 1

/-- `Σ(N) = {{x, y} : x ≠ y ∈ N} ⊆ C`.
See more: Bigelow, Braid groups are linear, §2, unnumbered.
Catalogue: qt-con-the-surfaces-n-and-n-associated-to-a-noodle. -/
def Noodle.surface {P : Finset ℂ} {d₁ d₂ : ℂ} (N : Noodle P d₁ d₂) :
    Set (UnorderedConfigTwo (puncturedDisc P)) :=
  {c | ∃ (x y : puncturedDisc P) (h : x ≠ y), (x : ℂ) ∈ Set.range N.arc ∧
    (y : ℂ) ∈ Set.range N.arc ∧ c = .mk x y h}

/-- Bigelow's cover `C̃ → C`: a connected covering with basepoint `c̃₀` over `c₀` and a deck action
of `⟨q, t⟩`, in which a loop `γ` at `c₀` lifts from `c̃₀` to `φ(γ) · c̃₀`, and `γ` lifts to a loop
iff `φ(γ) = 1` (so `π₁(C̃, c̃₀) = ker φ`).
Wider than the source: `D` is any subset of the complex plane, `P` any `Finset ℂ` and `c₀` any
basepoint, as for `windingHom`; the source's disc is one such `D`.
See more: Bigelow, Braid groups are linear, §1.1, unnumbered.
Catalogue: qt-def-the-covering-space-c-and-the-laurent-ring. -/
structure LKCover {D : Set ℂ} (P : Finset ℂ) (c₀ : UnorderedConfigTwo ↥(D \ (P : Set ℂ))) where
  /-- The total space `C̃`. -/
  Space : Type
  [topologicalSpace : TopologicalSpace Space]
  [mulAction : MulAction LKMonomial Space]
  /-- The covering map. -/
  proj : Space → UnorderedConfigTwo ↥(D \ (P : Set ℂ))
  isCoveringMap : IsCoveringMap proj
  pathConnectedSpace : PathConnectedSpace Space
  /-- The lift `c̃₀` of the basepoint. -/
  basepoint : Space
  proj_basepoint : proj basepoint = c₀
  continuous_smul : ∀ g : LKMonomial, Continuous fun x : Space => g • x
  proj_smul : ∀ (g : LKMonomial) (x : Space), proj (g • x) = proj x
  monodromy_basepoint : ∀ γ : FundamentalGroup _ c₀,
    (isCoveringMap.monodromyPerm c₀ γ ⟨basepoint, proj_basepoint⟩ : Space) =
      windingHom P c₀ γ • basepoint
  monodromy_eq_basepoint_iff : ∀ γ : FundamentalGroup _ c₀,
    (isCoveringMap.monodromyPerm c₀ γ ⟨basepoint, proj_basepoint⟩ : Space) = basepoint ↔
      windingHom P c₀ γ = 1

attribute [instance] LKCover.topologicalSpace LKCover.mulAction

/-- `Σ̃(N)`: the lift of `Σ(N)` through `c̃₀`, the component of its preimage containing `c̃₀`,
for a basepoint `c₀ ∈ Σ(N)` (the source's `c₀ = {d₁, d₂}`).
See more: Bigelow, Braid groups are linear, §2, unnumbered.
Catalogue: qt-con-the-surfaces-n-and-n-associated-to-a-noodle. -/
noncomputable def Noodle.liftedSurface {P : Finset ℂ} {c₀ : UnorderedConfigTwo ↥(Metric.closedBall (0 : ℂ) 1 \ (P : Set ℂ))}
    {d₁ d₂ : ℂ} (X : LKCover P c₀) (N : Noodle P d₁ d₂) (_h₀ : c₀ ∈ N.surface) :
    Set X.Space :=
  connectedComponentIn (X.proj ⁻¹' N.surface) X.basepoint

/-- The horizontal edge `Eᵢ` from `pᵢ` to `pᵢ₊₁` (`i` here is the source's `i - 1`).
See more: Bigelow, Braid groups are linear, §3.3, unnumbered.
Catalogue: qt-con-standard-edges-ei-and-noodles-ni-for-real-punctures. -/
def standardEdge {n : ℕ} (p : Fin n → ℝ) (i : Fin (n - 1)) :
    Path (p ⟨i, by have := i.2; omega⟩ : ℂ) (p ⟨i + 1, by have := i.2; omega⟩ : ℂ) where
  toFun s := (((1 - s : ℝ) * p ⟨i, by have := i.2; omega⟩ + s * p ⟨i + 1, by have := i.2; omega⟩ :
    ℝ) : ℂ)
  continuous_toFun := by fun_prop
  source' := by simp only [Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]
  target' := by simp only [Set.Icc.coe_one, sub_self, zero_mul, one_mul, zero_add]

/-- `N` is the standard noodle `Nᵢ` about the real puncture `pᵢ`, up to isotopy (Figure 3): it
runs in the lower half plane, crosses `ℝ` upwards at one of `a < pᵢ < b` in `(-1, 1)`, runs in the
upper half plane and crosses back down at the other, with no other puncture in `[a, b]`.
See more: Bigelow, Braid groups are linear, §3.3, unnumbered.
Catalogue: qt-con-standard-edges-ei-and-noodles-ni-for-real-punctures. -/
def Noodle.IsStandard {n : ℕ} (p : Fin n → ℝ) {d₁ d₂ : ℂ}
    (N : Noodle (Finset.univ.image fun k => (p k : ℂ)) d₁ d₂) (i : Fin n) : Prop :=
  ∃ (a b : ℝ) (s₁ s₂ : I), s₁ < s₂ ∧ ({N.arc s₁, N.arc s₂} : Set ℂ) = {(a : ℂ), (b : ℂ)} ∧
    (∀ s, s < s₁ → (N.arc s).im < 0) ∧ (∀ s, s₁ < s → s < s₂ → 0 < (N.arc s).im) ∧
    (∀ s, s₂ < s → (N.arc s).im < 0) ∧ -1 < a ∧ a < p i ∧ p i < b ∧ b < 1 ∧
    ∀ k, k ≠ i → p k ∉ Set.Icc a b

end BraidGroup

end
