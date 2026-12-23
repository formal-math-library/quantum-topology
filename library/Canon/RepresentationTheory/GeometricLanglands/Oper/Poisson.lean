import Canon.RepresentationTheory.GeometricLanglands.KacMoody.LocalFunctional
import Mathlib.Algebra.Lie.Subalgebra
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.RingTheory.Kaehler.Basic

noncomputable section

open scoped TensorProduct

/-- A family of rings specialising to `A₀` at `h = 0`: a central non-zero-divisor `h` of `A` (the
torsion-freeness (79) uses; flatness over `k[h]` is not imposed), and a surjection `π : A → A₀`
with kernel `hA`, so `A₀ ≅ A/hA`.
See more: beilinson-drinfeld-hitchin, §3.6.2, unnumbered.
Catalogue: rt-def-hayashi-bracket. -/
structure FlatDeformation (A A₀ : Type*) [Ring A] [Ring A₀] where
  h : A
  h_mul_comm : ∀ a, h * a = a * h
  h_mul_eq_zero : ∀ a, h * a = 0 → a = 0
  π : A →+* A₀
  π_surjective : Function.Surjective π
  π_eq_zero_iff : ∀ a, π a = 0 ↔ ∃ b, a = h * b

namespace FlatDeformation

variable {A A₀ : Type*} [Ring A] [Ring A₀] (D : FlatDeformation A A₀)

/-- `D_z(a) = [z, ã]/h mod h` for `z ∈ A` central modulo `h` and `ã` the chosen lift of `a ∈ A₀`.
See more: beilinson-drinfeld-hitchin, §3.6.1, Remark (i).
Catalogue: rt-con-canonical-lie-algebroid-morphism-z-der-int. -/
def hayashiDerivation (z : A) (hz : D.π z ∈ Subring.center A₀) (a : A₀) : A₀ :=
  D.π ((D.π_eq_zero_iff (z * Function.surjInv D.π_surjective a -
    Function.surjInv D.π_surjective a * z)).1 (by
      rw [map_sub, map_mul, map_mul, Function.surjInv_eq D.π_surjective]
      exact sub_eq_zero.2 (Subring.mem_center_iff.1 hz a).symm)).choose

/-- The Hayashi bracket `{z, z'} = [z̃, z̃']/h mod h` on the centre `Z` of `A₀` (formula (79));
for `A` the completed `U(𝔤̂ ⊗ K)` with `h = 1 − 1` it is the bracket on the centre of `U′⁰`.
See more: beilinson-drinfeld-hitchin, §3.6.2, unnumbered.
Catalogue: rt-def-hayashi-bracket. -/
def hayashiBracket (z z' : Subring.center A₀) : A₀ :=
  D.hayashiDerivation (Function.surjInv D.π_surjective z)
    (by rw [Function.surjInv_eq D.π_surjective]; exact z.2) z'

/-- `Int A₀`: the submodule of maps `A₀ → A₀`, over the centre `Z` of `A₀` acting by left
multiplication, spanned by the inner derivations `a ↦ x a − a x` (`z · ad_x = ad_{zx}`).
See more: beilinson-drinfeld-hitchin, §3.6.1, Remark (i).
Catalogue: rt-con-canonical-lie-algebroid-morphism-z-der-int. -/
def innerDerivations (A₀ : Type*) [Ring A₀] : Submodule (Subring.center A₀) (A₀ → A₀) :=
  Submodule.span _ (Set.range fun x a => x * a - a * x)

/-- `φ : Z → Der A₀/Int A₀`, `z ↦ D_z` modulo inner derivations.
See more: beilinson-drinfeld-hitchin, §3.6.1, Remark (i).
Catalogue: rt-con-canonical-lie-algebroid-morphism-z-der-int. -/
def outerHayashi (z : Subring.center A₀) : (A₀ → A₀) ⧸ innerDerivations A₀ :=
  Submodule.Quotient.mk (D.hayashiDerivation (Function.surjInv D.π_surjective z)
    (by rw [Function.surjInv_eq D.π_surjective]; exact z.2))

/-- `φ` as a derivation of the centre `Z` into the `Z`-module `(A₀ → A₀)/Int A₀`: additivity and
the Leibniz rule `φ(z₁ z₂) = z₁ φ(z₂) + z₂ φ(z₁)`.
See more: beilinson-drinfeld-hitchin, §3.6.1, Remark (i).
Catalogue: rt-con-canonical-lie-algebroid-morphism-z-der-int. -/
def outerHayashiDerivation :
    Derivation ℤ (Subring.center A₀) ((A₀ → A₀) ⧸ innerDerivations A₀) := by
  have hπh : D.π D.h = 0 := (D.π_eq_zero_iff D.h).2 ⟨1, (mul_one _).symm⟩
  have spec : ∀ {z : A} (hz : D.π z ∈ Subring.center A₀) {a : A₀} {ã b : A},
      D.π ã = a → z * ã - ã * z = D.h * b → D.hayashiDerivation z hz a = D.π b := by
    intro z hz a ã b ha hb
    unfold hayashiDerivation
    generalize_proofs p q
    obtain ⟨c, hc⟩ := (D.π_eq_zero_iff (Function.surjInv p a - ã)).1
      (by rw [map_sub, Function.surjInv_eq p, ha, sub_self])
    have hzh : z * D.h = D.h * z := (D.h_mul_comm z).symm
    have e : D.h * (q.choose - b - (z * c - c * z)) = 0 := by
      have h1 : D.h * (z * c) = z * (D.h * c) := by rw [← mul_assoc, ← hzh, mul_assoc]
      have h2 : D.h * (c * z) = (D.h * c) * z := by rw [mul_assoc]
      rw [mul_sub, mul_sub, mul_sub, ← q.choose_spec, ← hb, h1, h2, ← hc]
      noncomm_ring
    have e2 := sub_eq_zero.1 (D.h_mul_eq_zero _ e)
    have e3 : D.π q.choose - D.π b = D.π z * D.π c - D.π c * D.π z := by
      rw [← map_sub, ← map_mul, ← map_mul, ← map_sub, e2]
    rw [Subring.mem_center_iff.1 hz (D.π c), sub_self, sub_eq_zero] at e3
    exact e3
  have ex : ∀ {z : A} (hz : D.π z ∈ Subring.center A₀) (ã : A), ∃ b, z * ã - ã * z = D.h * b :=
    fun hz ã => (D.π_eq_zero_iff _).1
      (by rw [map_sub, map_mul, map_mul, Subring.mem_center_iff.1 hz, sub_self])
  have indep : ∀ (z : Subring.center A₀) {zl : A} (hzl : D.π zl = z),
      (Submodule.Quotient.mk (D.hayashiDerivation (Function.surjInv D.π_surjective (z : A₀))
        (by rw [Function.surjInv_eq D.π_surjective]; exact z.2)) :
          (A₀ → A₀) ⧸ innerDerivations A₀) =
        Submodule.Quotient.mk (D.hayashiDerivation zl (by rw [hzl]; exact z.2)) := by
    intro z zl hzl
    generalize_proofs p1 p2 p3
    rw [Submodule.Quotient.eq]
    obtain ⟨c, hc⟩ := (D.π_eq_zero_iff (Function.surjInv p1 (z : A₀) - zl)).1
      (by rw [map_sub, hzl, Function.surjInv_eq p1, sub_self])
    have key : D.hayashiDerivation (Function.surjInv p1 (z : A₀)) p2 -
        D.hayashiDerivation zl p3 = fun a => D.π c * a - a * D.π c := by
      funext a
      obtain ⟨ã, ha⟩ := D.π_surjective a
      obtain ⟨b, hb⟩ := ex p3 ã
      rw [Pi.sub_apply, spec p3 ha hb, spec p2 ha (b := b + (c * ã - ã * c)) ?_]
      · rw [map_add, map_sub, map_mul, map_mul, ha]; abel
      · have hz2 : Function.surjInv p1 (z : A₀) = zl + D.h * c := by rw [← hc]; abel
        have e : ã * (D.h * c) = D.h * (ã * c) := by
          rw [← mul_assoc, (D.h_mul_comm ã).symm, mul_assoc]
        rw [hz2, show ∀ x y : A, (x + y) * ã - ã * (x + y) = (x * ã - ã * x) + y * ã - ã * y
          by intro x y; noncomm_ring, e, hb]
        noncomm_ring
    rw [key]
    exact Submodule.subset_span ⟨D.π c, rfl⟩
  have lift : ∀ z : Subring.center A₀, D.π (Function.surjInv D.π_surjective (z : A₀)) = z :=
    fun z => Function.surjInv_eq D.π_surjective _
  exact Derivation.mk' (AddMonoidHom.toIntLinearMap
    { toFun := fun z => Submodule.Quotient.mk (D.hayashiDerivation
        (Function.surjInv D.π_surjective (z : A₀))
        (by rw [Function.surjInv_eq D.π_surjective]; exact z.2))
      map_zero' := by
        beta_reduce
        rw [indep 0 (zl := 0) (map_zero _)]
        refine (Submodule.Quotient.mk_eq_zero _).2 ?_
        rw [show D.hayashiDerivation 0 _ = 0 from funext fun a => by
          obtain ⟨ã, ha⟩ := D.π_surjective a
          rw [spec _ ha (b := 0) (by rw [zero_mul, mul_zero, sub_zero, mul_zero]), map_zero,
            Pi.zero_apply]]
        exact Submodule.zero_mem _
      map_add' := fun z₁ z₂ => by
        beta_reduce
        rw [indep (z₁ + z₂) (zl := Function.surjInv D.π_surjective (z₁ : A₀) +
          Function.surjInv D.π_surjective (z₂ : A₀)) (by rw [map_add, lift, lift]; rfl),
          ← Submodule.Quotient.mk_add]
        congr 1
        funext a
        obtain ⟨ã, ha⟩ := D.π_surjective a
        obtain ⟨b₁, hb₁⟩ := ex (by rw [lift]; exact z₁.2) ã
        obtain ⟨b₂, hb₂⟩ := ex (by rw [lift]; exact z₂.2) ã
        rw [Pi.add_apply, spec _ ha hb₁, spec _ ha hb₂, spec _ ha (b := b₁ + b₂) ?_, map_add]
        rw [mul_add D.h, ← hb₁, ← hb₂]
        noncomm_ring })
    fun z₁ z₂ => by
      have hc₁ : D.π (Function.surjInv D.π_surjective (z₁ : A₀)) ∈ Subring.center A₀ := by
        rw [lift]; exact z₁.2
      have hc₂ : D.π (Function.surjInv D.π_surjective (z₂ : A₀)) ∈ Subring.center A₀ := by
        rw [lift]; exact z₂.2
      change Submodule.Quotient.mk _ =
        z₁ • Submodule.Quotient.mk _ + z₂ • Submodule.Quotient.mk _
      rw [indep (z₁ * z₂) (zl := Function.surjInv D.π_surjective (z₁ : A₀) *
          Function.surjInv D.π_surjective (z₂ : A₀)) (by rw [map_mul, lift, lift]; rfl),
        ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul,
        ← Submodule.Quotient.mk_add]
      congr 1
      funext a
      obtain ⟨ã, ha⟩ := D.π_surjective a
      obtain ⟨b₁, hb₁⟩ := ex hc₁ ã
      obtain ⟨b₂, hb₂⟩ := ex hc₂ ã
      rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Subring.smul_def, Subring.smul_def,
        smul_eq_mul, smul_eq_mul, spec hc₁ ha hb₁, spec hc₂ ha hb₂,
        spec _ ha (b := Function.surjInv D.π_surjective (z₁ : A₀) * b₂ +
          b₁ * Function.surjInv D.π_surjective (z₂ : A₀)) ?_,
        map_add, map_mul, map_mul, lift, lift, Subring.mem_center_iff.1 z₂.2 (D.π b₁)]
      set l₁ := Function.surjInv D.π_surjective (z₁ : A₀)
      set l₂ := Function.surjInv D.π_surjective (z₂ : A₀)
      have e : D.h * (l₁ * b₂) = l₁ * (D.h * b₂) := by
        rw [← mul_assoc, ← mul_assoc, D.h_mul_comm l₁]
      have e2 : D.h * (b₁ * l₂) = (D.h * b₁) * l₂ := (mul_assoc _ _ _).symm
      rw [mul_add, e, e2, ← hb₂, ← hb₁]
      noncomm_ring

/-- `Φ : Ω¹_Z → Der A₀/Int A₀`, the `Z`-linear map with `Φ(dz) = φ(z)`, from the universal
property of Kähler differentials applied to the derivation `φ`.
See more: beilinson-drinfeld-hitchin, §3.6.1, Remark (i).
Catalogue: rt-con-canonical-lie-algebroid-morphism-z-der-int. -/
def hayashiKaehler :
    Ω[Subring.center A₀⁄ℤ] →ₗ[Subring.center A₀] (A₀ → A₀) ⧸ innerDerivations A₀ :=
  D.outerHayashiDerivation.liftKaehlerDifferential

end FlatDeformation

namespace Ideal
variable {Z : Type*} [CommRing Z] (I : Ideal Z) (β : Z →+ Z →+ Z)

/-- The bracket of the Lie algebroid `I/I²`, `[ā, b̄] = {a, b} mod I²`, for a biadditive
biderivation `β` (Leibniz in each slot) with `{I, I} ⊂ I`; these make the class independent of
the chosen lifts `a, b ∈ I`.
See more: beilinson-drinfeld-hitchin, §3.6.5, unnumbered.
Catalogue: rt-con-lie-algebroid-i-i-z-g. -/
def cotangentBracket (_hL : ∀ u v w, β (u * v) w = u * β v w + v * β u w)
    (_hR : ∀ w u v, β w (u * v) = u * β w v + v * β w u)
    (hI : ∀ a ∈ I, ∀ b ∈ I, β a b ∈ I) (x y : I.Cotangent) : I.Cotangent :=
  I.toCotangent ⟨β (Function.surjInv (f := ⇑I.toCotangent) I.toCotangent_surjective x : I)
    (Function.surjInv (f := ⇑I.toCotangent) I.toCotangent_surjective y : I),
    hI _ (Function.surjInv (f := ⇑I.toCotangent) I.toCotangent_surjective x).2 _
      (Function.surjInv (f := ⇑I.toCotangent) I.toCotangent_surjective y).2⟩

/-- The anchor `I/I² → Der(Z/I)`, `ā ↦ (z̄ ↦ {a, z} mod I)`, for a biadditive biderivation `β`
with `{I, I} ⊂ I`; for the Gelfand–Dikii bracket on `A_𝔤(K)` it is the map (123) `φ ↦ d_φ`.
See more: beilinson-drinfeld-hitchin, §3.6.5, unnumbered.
Catalogue: rt-con-lie-algebroid-i-i-z-g. -/
def cotangentAnchor (_hL : ∀ u v w, β (u * v) w = u * β v w + v * β u w)
    (hR : ∀ w u v, β w (u * v) = u * β w v + v * β w u)
    (hI : ∀ a ∈ I, ∀ b ∈ I, β a b ∈ I) (x : I.Cotangent) : Derivation ℤ (Z ⧸ I) (Z ⧸ I) :=
  have hx := (Function.surjInv (f := ⇑I.toCotangent) I.toCotangent_surjective x).2
  have hs : ∀ z, Ideal.Quotient.mk I
      (Function.surjInv (f := ⇑(Ideal.Quotient.mk I)) Ideal.Quotient.mk_surjective z) = z :=
    Function.surjInv_eq _
  have key : ∀ u v, Ideal.Quotient.mk I u = Ideal.Quotient.mk I v →
      Ideal.Quotient.mk I (β (Function.surjInv (f := ⇑I.toCotangent)
        I.toCotangent_surjective x : I) u) = Ideal.Quotient.mk I (β (Function.surjInv
          (f := ⇑I.toCotangent) I.toCotangent_surjective x : I) v) := fun u v huv => by
    rw [Ideal.Quotient.eq, ← map_sub]
    exact hI _ hx _ (Ideal.Quotient.eq.1 huv)
  Derivation.mk' (AddMonoidHom.toIntLinearMap
    { toFun z := Ideal.Quotient.mk I
        (β (Function.surjInv (f := ⇑I.toCotangent) I.toCotangent_surjective x : I)
        (Function.surjInv (f := ⇑(Ideal.Quotient.mk I)) Ideal.Quotient.mk_surjective z))
      map_zero' := by
        rw [key _ 0 (by rw [hs, map_zero]), map_zero, map_zero]
      map_add' z w := by
        rw [key _ (Function.surjInv (f := ⇑(Ideal.Quotient.mk I)) Ideal.Quotient.mk_surjective z +
          Function.surjInv (f := ⇑(Ideal.Quotient.mk I)) Ideal.Quotient.mk_surjective w)
          (by rw [map_add, hs, hs, hs]), map_add, map_add] })
    fun z w => by
      change Ideal.Quotient.mk I _ = z • Ideal.Quotient.mk I _ + w • Ideal.Quotient.mk I _
      rw [key _ (Function.surjInv (f := ⇑(Ideal.Quotient.mk I)) Ideal.Quotient.mk_surjective z *
          Function.surjInv (f := ⇑(Ideal.Quotient.mk I)) Ideal.Quotient.mk_surjective w)
          (by rw [map_mul, hs, hs, hs]), hR, map_add, map_mul, map_mul, hs, hs, smul_eq_mul,
        smul_eq_mul]

end Ideal

/-- `v_{jk}(η)`: the coefficient of `t^k (dt)^{d_j}` in `P(η)`, `P = p_j ∈ Sym 𝔤`, `η ∈ 𝔤* ⊗ ω_O`
(`dt` trivialised; formula (105)), through `𝔤*[[t]] ⊂ 𝔤*((t))`.
See more: beilinson-drinfeld-hitchin, §3.7.10, unnumbered.
Catalogue: rt-con-generators-p-j-v-jk-z-cl-g-lifts-u-j-u-jk-z-g. -/
def LieAlgebra.FormalLoopAlgebra.invariantCoefficient (k : Type*) [CommRing k] {L : Type*}
    [AddCommGroup L] [Module k L] (P : SymmetricAlgebra k L) (n : ℕ)
    (η : PowerSeries k ⊗[k] Module.Dual k L) : k :=
  (polynomialSeries k P
    (((HahnSeries.ofPowerSeriesAlg ℤ k).toLinearMap.rTensor (Module.Dual k L)) η)).coeff n

/-- `u_{jk} = L^k u_j / k!` (for `L = L₋₁ = −d/dt` acting on `z_𝔤(O)` or `z^cl_𝔤(O)`), over a
field of characteristic zero (the source works over `C`).
See more: beilinson-drinfeld-hitchin, §3.7.10, unnumbered.
Catalogue: rt-con-generators-p-j-v-jk-z-cl-g-lifts-u-j-u-jk-z-g. -/
def Module.End.dividedPower {k M : Type*} [Field k] [CharZero k] [AddCommGroup M] [Module k M]
    (L : Module.End k M) (u : M) (n : ℕ) : M :=
  ((n.factorial : k)⁻¹) • (L ^ n) u

namespace AlgebraicGeometry

/-- An affine `G`-torsor `F = Spec P → X = Spec R` for the affine group `G = Spec H`: an
`R`-algebra coaction `ρ : P → P ⊗ H` satisfying the counit and coassociativity laws, with
`P ⊗_R P ≅ P ⊗ H` through `p ⊗ q ↦ (p ⊗ 1) ρ(q)` and `P` faithfully flat over `R` (the torsor
fields of `DerOTorsor`, restated without its `Der O`-action).
See more: beilinson-drinfeld-hitchin, §3.1.14, unnumbered.
Catalogue: rt-con-atiyah-algebroid. -/
structure AffineTorsor (k R P H : Type*) [CommRing k] [CommRing R] [Algebra k R] [CommRing P]
    [Algebra k P] [Algebra R P] [IsScalarTower k R P] [CommRing H] [HopfAlgebra k H] where
  coaction : P →ₐ[R] P ⊗[k] H
  coaction_counit : (TensorProduct.rid k P).toLinearMap ∘ₗ (Coalgebra.counit (R := k)).lTensor P
    ∘ₗ (coaction.restrictScalars k).toLinearMap = LinearMap.id
  coaction_coassoc : (TensorProduct.assoc k P H H).toLinearMap ∘ₗ
    (coaction.restrictScalars k).toLinearMap.rTensor H ∘ₗ (coaction.restrictScalars k).toLinearMap
    = (Coalgebra.comul (R := k)).lTensor P ∘ₗ (coaction.restrictScalars k).toLinearMap
  bijective : Function.Bijective
    (Algebra.TensorProduct.lift Algebra.TensorProduct.includeLeft coaction fun _ _ ↦
      Commute.all _ _ : P ⊗[R] P →ₐ[R] P ⊗[k] H)
  faithfullyFlat : Module.FaithfullyFlat R P

end AlgebraicGeometry

namespace Derivation

variable {k R P H : Type*} [CommRing k] [CommRing R] [Algebra k R] [CommRing P] [Algebra k P]
  [Algebra R P] [IsScalarTower k R P] [CommRing H] [HopfAlgebra k H]
  (F : AlgebraicGeometry.AffineTorsor k R P H)

/-- The Atiyah algebroid `E_F`: derivations of `P` (functions on the `G`-torsor `F → X = Spec R`)
preserving the functions pulled back from `X` and commuting with the coaction `ρ : P → P ⊗ H`
(`H = k[G]`).
See more: beilinson-drinfeld-hitchin, §3.1.14, unnumbered.
See more: ben-zvi-sakellaridis-venkatesh-relative, §13.6, unnumbered, formula (13.9).
Catalogue: rt-con-atiyah-algebroid. -/
def atiyahAlgebroid : LieSubalgebra k (Derivation k P P) where
  carrier := {D | (∀ r : R, D (algebraMap R P r) ∈ Set.range (algebraMap R P)) ∧
    ∀ p, F.coaction (D p) = (D : P →ₗ[k] P).rTensor H (F.coaction p)}
  zero_mem' := ⟨fun _ => ⟨0, by rw [map_zero, Derivation.zero_apply]⟩, fun p => by
    rw [Derivation.zero_apply, map_zero, Derivation.coe_zero_linearMap, LinearMap.rTensor_zero,
      LinearMap.zero_apply]⟩
  add_mem' {D₁ D₂} h₁ h₂ := ⟨fun r => by
    obtain ⟨a, ha⟩ := h₁.1 r
    obtain ⟨b, hb⟩ := h₂.1 r
    exact ⟨a + b, by rw [map_add, ha, hb, Derivation.add_apply]⟩, fun p => by
    rw [Derivation.add_apply, map_add, h₁.2, h₂.2, Derivation.coe_add_linearMap,
      LinearMap.rTensor_add, LinearMap.add_apply]⟩
  smul_mem' c D hD := ⟨fun r => by
    obtain ⟨a, ha⟩ := hD.1 r
    exact ⟨c • a, by
      rw [Derivation.smul_apply, ← ha, Algebra.smul_def c a, map_mul,
        ← IsScalarTower.algebraMap_apply, ← Algebra.smul_def]⟩, fun p => by
    have hc : F.coaction (algebraMap k P c) = algebraMap k (P ⊗[k] H) c :=
      (F.coaction.restrictScalars k).commutes c
    rw [Derivation.smul_apply, Algebra.smul_def, map_mul, hc, hD.2, ← Algebra.smul_def,
      Derivation.coe_smul_linearMap, LinearMap.rTensor_smul, LinearMap.smul_apply]⟩
  lie_mem' {D₁ D₂} h₁ h₂ := ⟨fun r => by
    obtain ⟨a, ha⟩ := h₂.1 r
    obtain ⟨b, hb⟩ := h₁.1 a
    obtain ⟨a', ha'⟩ := h₁.1 r
    obtain ⟨b', hb'⟩ := h₂.1 a'
    exact ⟨b - b', by rw [Derivation.commutator_apply, ← ha, ← ha', ← hb, ← hb', map_sub]⟩,
    fun p => by
      rw [Derivation.commutator_apply, map_sub, h₁.2 (D₂ p), h₂.2 (D₁ p), h₂.2 p, h₁.2 p,
        Derivation.commutator_coe_linear_map, Ring.lie_def, LinearMap.rTensor_sub,
        LinearMap.rTensor_mul, LinearMap.rTensor_mul, LinearMap.sub_apply, Module.End.mul_apply,
        Module.End.mul_apply]⟩

/-- The anchor `π : E_F → Θ_X`: restriction of an infinitesimal symmetry to the functions on `X`
(well defined as `R → P` is injective, `P` being faithfully flat over `R`).
See more: beilinson-drinfeld-hitchin, §3.1.14, unnumbered.
See more: ben-zvi-sakellaridis-venkatesh-relative, §13.6, unnumbered, formula (13.9).
Catalogue: rt-con-atiyah-algebroid. -/
def atiyahAnchor (D : atiyahAlgebroid F) : Derivation k R R :=
  have := F.faithfullyFlat
  have inj := FaithfulSMul.algebraMap_injective R P
  have spec : ∀ r, algebraMap R P (D.2.1 r).choose = (D : Derivation k P P) (algebraMap R P r) :=
    fun r => (D.2.1 r).choose_spec
  have smul_alg : ∀ (c : k) (a : R), algebraMap R P (c • a) = c • algebraMap R P a := fun c a => by
    rw [Algebra.smul_def c a, map_mul, ← IsScalarTower.algebraMap_apply, ← Algebra.smul_def]
  Derivation.mk'
    { toFun r := (D.2.1 r).choose
      map_add' a b := inj ((spec _).trans (by simp only [map_add, spec]))
      map_smul' c a := inj ((spec _).trans (by
        simp only [spec, RingHom.id_apply, smul_alg, Derivation.map_smul])) }
    fun a b => inj ((spec (a * b)).trans (by
      change _ = algebraMap R P (a * (D.2.1 b).choose + b * (D.2.1 a).choose)
      simp only [spec, map_mul, Derivation.leibniz, map_add, smul_eq_mul]))

end Derivation

namespace AlgebraicGeometry
/-- The linear data of an oper `F = (F_B, ∇)` on `Spec O`: `n_F^O ⊂ 𝔤_F^O = G`, `b_F^O ⊗ ω_O ⊂
𝔤_F^O ⊗ ω_O = GΩ` and the connection `∇ : G → GΩ`, with `∇(n_F^O) ⊂ b_F^O ⊗ ω_O`.
See more: beilinson-drinfeld-hitchin, §3.7.17, unnumbered, equations (121)-(122).
Catalogue: rt-con-tangent-space-op-g-conormal-description-i-i. -/
structure OperTangentDatum (k G GΩ : Type*) [CommRing k] [AddCommGroup G] [Module k G]
    [AddCommGroup GΩ] [Module k GΩ] where
  n : Submodule k G
  bΩ : Submodule k GΩ
  nabla : G →ₗ[k] GΩ
  map_n_le : n.map nabla ≤ bΩ

/-- An oper datum with its Lie structure: the bracket of `𝔤_F^O = G`, the `G`-module
`𝔤_F^O ⊗ ω_O = GΩ`, and `∇` a connection compatible with the bracket,
`∇⁅u, v⁆ = ⁅u, ∇v⁆ − ⁅v, ∇u⁆`.
See more: beilinson-drinfeld-hitchin, §3.7, unnumbered (equation (126)).
Catalogue: rt-def-lie-subalgebra-af-kernel-oper-tangent-space-operator. -/
structure OperLieDatum (k G GΩ : Type*) [CommRing k] [LieRing G] [LieAlgebra k G]
    [AddCommGroup GΩ] [Module k GΩ] [LieRingModule G GΩ] extends OperTangentDatum k G GΩ where
  nabla_lie : ∀ u v, nabla ⁅u, v⁆ = ⁅u, nabla v⁆ - ⁅v, nabla u⁆

namespace OperTangentDatum

variable {k G GΩ : Type*} [CommRing k] [AddCommGroup G] [Module k G] [AddCommGroup GΩ]
  [Module k GΩ] (D : OperTangentDatum k G GΩ)

/-- `T_F Op_𝔤(O) = Coker(∇ : n_F^O → b_F^O ⊗ ω_O)` (equation (121)).
See more: beilinson-drinfeld-hitchin, §3.7.17, unnumbered, equations (121)-(122).
Catalogue: rt-con-tangent-space-op-g-conormal-description-i-i. -/
abbrev TangentSpace : Type _ := D.bΩ ⧸ (D.n.map D.nabla).comap D.bΩ.subtype

/-- `T_F^⊥ Op_𝔤(O) = {u ∈ 𝔤_F^O | ∇u ∈ b_F^O ⊗ ω_O}/n_F^O` (equation (122)), the fibre of `I/I²`.
See more: beilinson-drinfeld-hitchin, §3.7.17, unnumbered, equations (121)-(122).
Catalogue: rt-con-tangent-space-op-g-conormal-description-i-i. -/
abbrev ConormalSpace : Type _ := D.bΩ.comap D.nabla ⧸ D.n.comap (D.bΩ.comap D.nabla).subtype

/-- The operator (125) `∇ : T_F^⊥ Op_𝔤(O) → T_F Op_𝔤(O)`, `[u] ↦ [∇u]`: the map (124) induced by
the anchor (123) of `I/I²`.
See more: beilinson-drinfeld-hitchin, §3.7, unnumbered (equations (123)-(125)).
Catalogue: rt-con-explicit-anchor-map-i-i-2-tangent-space-incarnation. -/
def conormalToTangent : D.ConormalSpace →ₗ[k] D.TangentSpace :=
  Submodule.mapQ _ _ (D.nabla.restrict fun _ hu => hu) fun u hu =>
    Submodule.mem_map_of_mem (f := D.nabla) (r := (u : G)) hu

/-- `a_F`, the kernel of (124)/(125); equal to `{u ∈ 𝔤_F^O | ∇u = 0}` by (126) when
`n_F^O ∩ ker ∇ = 0` (see `OperLieDatum.flatToConormal`).
See more: beilinson-drinfeld-hitchin, §3.7, unnumbered (equation (126)).
Catalogue: rt-def-lie-subalgebra-af-kernel-oper-tangent-space-operator. -/
def kernelAlgebra : Submodule k D.ConormalSpace := LinearMap.ker D.conormalToTangent

/-- `ψ : T_F^⊥ Op_𝔤(O) → (𝔤_F/n_F)_0`, evaluation at `0 ∈ Spec O`, for `𝔤_F^O = O ⊗ 𝔤`
(`F` trivialised on `Spec O`); the fibre `n₀ ⊂ 𝔤` of `n_F` at `0` is the image of `n_F^O` under
evaluation at `0`.
See more: beilinson-drinfeld-hitchin, §3.8.20, unnumbered (equation (144)).
Catalogue: rt-con-maps-phi-psi-fiber-i-i-2-fiber-g-univ-n-univ. -/
def evalAtOrigin {g : Type*} [AddCommGroup g] [Module k g] {GΩ' : Type*} [AddCommGroup GΩ']
    [Module k GΩ'] (D : OperTangentDatum k (PowerSeries k ⊗[k] g) GΩ') :
    D.ConormalSpace →ₗ[k]
      g ⧸ D.n.map ((TensorProduct.lid k g).toLinearMap ∘ₗ (PowerSeries.coeff 0).rTensor g) :=
  Submodule.mapQ _ _ ((TensorProduct.lid k g).toLinearMap ∘ₗ (PowerSeries.coeff 0).rTensor g ∘ₗ
    Submodule.subtype _) fun _ hu => Submodule.mem_map_of_mem hu

end OperTangentDatum

namespace OperLieDatum

variable {k G GΩ : Type*} [CommRing k] [LieRing G] [LieAlgebra k G] [AddCommGroup GΩ]
  [Module k GΩ] [LieRingModule G GΩ] (D : OperLieDatum k G GΩ)

/-- `a_F = {u ∈ 𝔤_F^O | ∇u = 0}` (equation (126)), the Lie subalgebra of flat sections: closed
under the bracket by `∇⁅u, v⁆ = ⁅u, ∇v⁆ − ⁅v, ∇u⁆`.
See more: beilinson-drinfeld-hitchin, §3.7, unnumbered (equation (126)).
Catalogue: rt-def-lie-subalgebra-af-kernel-oper-tangent-space-operator. -/
def flatAlgebra : LieSubalgebra k G :=
  { LinearMap.ker D.nabla with
    lie_mem' := fun {u v} hu hv => by
      change D.nabla ⁅u, v⁆ = 0
      rw [D.nabla_lie, LinearMap.mem_ker.1 hu, LinearMap.mem_ker.1 hv, lie_zero, lie_zero,
        sub_zero] }

/-- The comparison (126) `a_F → T_F^⊥ Op_𝔤(O)`, `u ↦ [u]`: a flat section lies in
`{u | ∇u ∈ b_F^O ⊗ ω_O}`; its image is the kernel of (124)/(125), and it is injective when
`n_F^O ∩ ker ∇ = 0`.
See more: beilinson-drinfeld-hitchin, §3.7, unnumbered (equation (126)).
Catalogue: rt-def-lie-subalgebra-af-kernel-oper-tangent-space-operator. -/
def flatToConormal : D.flatAlgebra →ₗ[k] D.ConormalSpace where
  toFun u := Submodule.Quotient.mk ⟨u, by
    change D.nabla u ∈ D.bΩ
    rw [LinearMap.mem_ker.1 u.2]
    exact zero_mem _⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end OperLieDatum
end AlgebraicGeometry
