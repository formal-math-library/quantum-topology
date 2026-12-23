import Canon.RingTheory.Coalgebra.Convolution
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.TensorAlgebra.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import Canon.Aliases.AlgebraC

open CategoryTheory Coalgebra WithConv Polynomial Filter

universe u v

namespace ConvolutionSanity

/-- Along evaluation at `0`, `γ : ℚ[X] → ℚ[X]`, the map `Hom(ℚ, ℚ[X]) → Hom(ℚ, ℚ[X])` sends
`1 ↦ X` to `1 ↦ 0`: it composes with `γ` (it is not the identity).
Catalogue: ht-def-convolution-algebra-hom-c-d-of-a-coalgebra-and-an-algebra. -/
theorem convMap_aeval_zero :
    AlgHom.convMap ℚ (aeval (0 : ℚ[X])) (toConv (LinearMap.toSpanSingleton ℚ ℚ[X] X)) =
      toConv (LinearMap.toSpanSingleton ℚ ℚ[X] 0) := by
  ext : 1
  refine LinearMap.ext_ring ?_
  simp

/-- Under `Hom_ℚ(ℚ, D) ≅ D`, `α ↦ α 1`, the map induced by `aeval 2 : ℚ[X] → ℚ` is evaluation
at `2`.
Catalogue: ht-def-convolution-algebra-hom-c-d-of-a-coalgebra-and-an-algebra. -/
theorem convMap_aeval_two (p : ℚ[X]) :
    AlgHom.convMap ℚ (aeval (2 : ℚ)) (toConv (LinearMap.toSpanSingleton ℚ ℚ[X] p)) =
      toConv (LinearMap.toSpanSingleton ℚ ℚ (p.eval 2)) := by
  ext : 1
  refine LinearMap.ext_ring ?_
  simp

/-- The coalgebra endomorphism of the grouplike coalgebra `ℚ[Bool]` (basis `[b]`,
`Δ[b] = [b] ⊗ [b]`, `ε[b] = 1`) sending both basis elements to `[true]`. -/
noncomputable def collapse : (Bool →₀ ℚ) →ₗc[ℚ] (Bool →₀ ℚ) where
  toLinearMap := Finsupp.lmapDomain ℚ ℚ (fun _ => true)
  counit_comp := by ext; simp
  map_comp_comul := by ext; simp

/-- `collapse` is `mapDomain` of the constant map. -/
lemma collapse_apply (c : Bool →₀ ℚ) : collapse c = Finsupp.mapDomain (fun _ => true) c := rfl

/-- Along `collapse`, the coordinate functional at `true` pulls back to a functional taking the
value `1` at `[false]`: the induced map precomposes with the coalgebra map.
Catalogue: ht-def-convolution-algebra-hom-c-d-of-a-coalgebra-and-an-algebra. -/
theorem convComap_collapse :
    CoalgHom.convComap ℚ collapse (toConv (Finsupp.lapply true)) (Finsupp.single false 1) = 1 := by
  simp [collapse_apply]

/-- Pulling `1 ↦ X` in `Hom(ℚ, ℚ[X])` back along the counit `ε : ℚ[Bool] → ℚ` gives the map
`c ↦ ε(c) X`, which is `X` on each grouplike basis element.
Catalogue: ht-def-convolution-algebra-hom-c-d-of-a-coalgebra-and-an-algebra. -/
theorem convComap_counit (b : Bool) :
    CoalgHom.convComap ℚ[X] (Coalgebra.counitCoalgHom ℚ (Bool →₀ ℚ))
      (toConv (LinearMap.toSpanSingleton ℚ ℚ[X] X)) (Finsupp.single b 1) = X := by
  simp

/-- `ℚ` as an object of `CAlg^fd_ℚ`. -/
abbrev ratAlg : FDCommAlgCat ℚ := ⟨CommAlgCat.of ℚ ℚ, inferInstanceAs (Module.Finite ℚ ℚ)⟩

/-- Evaluation at `1` on `ℚ^∨ = Hom_ℚ(ℚ, ℚ)`, an algebra map to `ℚ`. -/
noncomputable def evalOne : WithConv (ℚ →ₗ[ℚ] ℚ) →ₐ[ℚ] ℚ where
  toFun ψ := ψ 1
  map_one' := by simp
  map_mul' ψ χ := by simp
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' r := by simp

/-- For the trivial coalgebra `C = ℚ`, `Spf C^∨ (ℚ)` is a single point.
Catalogue: ht-con-formal-spectrum-3. -/
theorem formalSpectrum_base_unique :
    Nonempty ((Coalgebra.formalSpectrum ℚ ℚ).obj ratAlg) ∧
      Subsingleton ((Coalgebra.formalSpectrum ℚ ℚ).obj ratAlg) := by
  refine ⟨⟨⟨evalOne, ⊤, Module.Finite.fg_top, fun ψ hψ => hψ 1 Submodule.mem_top⟩⟩,
    ⟨fun φ₁ φ₂ => Subtype.ext ?_⟩⟩
  ext ψ
  have hψ : ψ = algebraMap ℚ (WithConv (ℚ →ₗ[ℚ] ℚ)) (ψ 1) :=
    WithConv.ext (LinearMap.ext_ring (by simp))
  rw [hψ, AlgHom.commutes, AlgHom.commutes]

/-- For a finite-dimensional coalgebra every algebra map `C^∨ → A` is a point of `Spf C^∨ (A)`.
Catalogue: ht-con-formal-spectrum-3. -/
theorem formalSpectrum_of_finite (K : Type u) [Field K] (C : Type v) [AddCommGroup C]
    [Module K C] [Coalgebra K C] [Module.Finite K C] (A : FDCommAlgCat K)
    (φ : WithConv (C →ₗ[K] K) →ₐ[K] A.obj) :
    ∃ x : (Coalgebra.formalSpectrum K C).obj A, x.1 = φ :=
  ⟨⟨φ, ⊤, Module.Finite.fg_top, fun ψ hψ => by
    have : ψ = 0 := WithConv.ext (LinearMap.ext fun c => hψ c Submodule.mem_top)
    rw [this, map_zero]⟩, rfl⟩

/-- `𝔽₂` as an object of `CAlg^fd_𝔽₂`. -/
abbrev zmodAlg : FDCommAlgCat (ZMod 2) :=
  ⟨CommAlgCat.of (ZMod 2) (ZMod 2), inferInstanceAs (Module.Finite (ZMod 2) (ZMod 2))⟩

/-- The values of `ψ ∈ C^∨` on the grouplike basis `[n]` of `C = 𝔽₂[ℕ]`: a ring map `C^∨ → 𝔽₂^ℕ`. -/
noncomputable def evalSingles :
    WithConv ((ℕ →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2) →+* (ℕ → ZMod 2) where
  toFun ψ n := ψ (Finsupp.single n 1)
  map_one' := by ext n; simp
  map_mul' ψ χ := by ext n; simp
  map_zero' := rfl
  map_add' _ _ := rfl

open Classical in
/-- The limit along a non-principal ultrafilter, a ring map `𝔽₂^ℕ → 𝔽₂`. -/
noncomputable def ultraLimit : (ℕ → ZMod 2) →+* ZMod 2 where
  toFun f := if ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), f n = 1 then 1 else 0
  map_one' := if_pos (Eventually.of_forall fun _ => rfl)
  map_zero' := if_neg fun h => by simpa using h.exists
  map_mul' f g := by
    have key : ∀ a b : ZMod 2, a * b = 1 ↔ a = 1 ∧ b = 1 := by decide
    simp only [Pi.mul_apply, key, eventually_and]
    split_ifs <;> first | decide | simp_all
  map_add' f g := by
    have key : ∀ a b : ZMod 2, a + b = 1 ↔ (a = 1 ∧ ¬b = 1) ∨ (¬a = 1 ∧ b = 1) := by decide
    simp only [Pi.add_apply, key, Ultrafilter.eventually_or, eventually_and,
      Ultrafilter.eventually_not]
    split_ifs <;> first | decide | simp_all

lemma ultraLimit_of_eventually {f : ℕ → ZMod 2}
    (h : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), f n = 1) : ultraLimit f = 1 :=
  if_pos h

/-- The character `ψ ↦ lim_U ψ[n]` of `C^∨` for `C = 𝔽₂[ℕ]`. -/
noncomputable def ultraChar : WithConv ((ℕ →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2) →ₐ[ZMod 2] ZMod 2 where
  toRingHom := ultraLimit.comp evalSingles
  commutes' r := by
    rcases (by decide : ∀ r : ZMod 2, r = 0 ∨ r = 1) r with rfl | rfl <;> simp

/-- Continuity is a real condition: for the grouplike coalgebra `C = 𝔽₂[ℕ]`, the algebra map
`C^∨ = 𝔽₂^ℕ → 𝔽₂` given by a non-principal ultrafilter is not a point of `Spf C^∨ (𝔽₂)`.
Catalogue: ht-con-formal-spectrum-3. -/
theorem formalSpectrum_val_not_surjective :
    ¬ Function.Surjective
      (fun x : (Coalgebra.formalSpectrum (ZMod 2) (ℕ →₀ ZMod 2)).obj zmodAlg => x.1) := by
  intro hsurj
  obtain ⟨⟨φ, V, hVfg, hV⟩, hφ⟩ := hsurj ultraChar
  obtain ⟨S, rfl⟩ := hVfg
  let T : Finset ℕ := S.biUnion (·.support)
  let w : ℕ → ZMod 2 := fun n => if n ∈ T then 0 else 1
  let ψ : WithConv ((ℕ →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2) :=
    toConv (Finsupp.linearCombination (ZMod 2) w)
  have hle : Submodule.span (ZMod 2) (S : Set (ℕ →₀ ZMod 2)) ≤
      LinearMap.ker (Finsupp.linearCombination (ZMod 2) w) := by
    rw [Submodule.span_le]
    intro s hs
    simp only [SetLike.mem_coe, LinearMap.mem_ker, Finsupp.linearCombination_apply,
      Finsupp.sum]
    refine Finset.sum_eq_zero fun n hn => ?_
    have : n ∈ T := Finset.mem_biUnion.mpr ⟨s, hs, hn⟩
    simp [w, this]
  have h0 : φ ψ = 0 := hV ψ fun c hc => hle hc
  have hφ' : φ = ultraChar := hφ
  subst hφ'
  have h1 : ultraChar ψ = 1 := by
    show ultraLimit (evalSingles ψ) = 1
    refine ultraLimit_of_eventually
      (mem_of_superset (compl_mem_hyperfilter_of_finite T.finite_toSet) fun n hn => ?_)
    show Finsupp.linearCombination (ZMod 2) w (Finsupp.single n 1) = 1
    rw [Finsupp.linearCombination_single, one_smul]
    exact if_neg hn
  exact absurd (h1.symm.trans h0) one_ne_zero

/-- The tensor algebra on the zero module is the
ground ring, `T(0) ≅ ℚ` through `algebraMap`.
Catalogue: ht-def-tensor-algebra-2. -/
theorem tensorAlgebra_zero_bijective :
    Function.Bijective (algebraMap ℚ (TensorAlgebra ℚ PUnit.{1})) := by
  refine ⟨(TensorAlgebra.algebraMap_leftInverse PUnit).injective, fun x => ?_⟩
  induction x using TensorAlgebra.induction with
  | algebraMap r => exact ⟨r, rfl⟩
  | ι m => exact ⟨0, by rw [map_zero, Subsingleton.elim m 0, map_zero]⟩
  | mul a b ha hb =>
    obtain ⟨r, rfl⟩ := ha
    obtain ⟨s, rfl⟩ := hb
    exact ⟨r * s, map_mul _ _ _⟩
  | add a b ha hb =>
    obtain ⟨r, rfl⟩ := ha
    obtain ⟨s, rfl⟩ := hb
    exact ⟨r + s, map_add _ _ _⟩

end ConvolutionSanity

namespace AliasAgreement.AlgebraC
open CategoryTheory

/-- Agreement with Mathlib, restated from `Canon/Aliases`.
Node: ht-def-free-algebra-2. -/
theorem freeNonUnitalNonAssocAlgebra_agreement (R : Type*) {X A : Type*} [CommRing R]
    [NonUnitalNonAssocSemiring A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
    (f : X → A) :
    (∃! F : FreeNonUnitalNonAssocAlgebra R X →ₙₐ[R] A,
      ∀ x, F (FreeNonUnitalNonAssocAlgebra.of R x) = f x) ∧
    (∀ x, FreeNonUnitalNonAssocAlgebra.lift R f (FreeNonUnitalNonAssocAlgebra.of R x) = f x) ∧
    (∀ x : X, FreeNonUnitalNonAssocAlgebra.of R x = MonoidAlgebra.single (FreeMagma.of x) 1) ∧
    (∀ (m n : FreeMagma X) (a b : R),
      (MonoidAlgebra.single m a * MonoidAlgebra.single n b : FreeNonUnitalNonAssocAlgebra R X) =
        MonoidAlgebra.single (m * n) (a * b)) ∧
    Submodule.span R (Set.range fun m : FreeMagma X =>
      (MonoidAlgebra.single m 1 : FreeNonUnitalNonAssocAlgebra R X)) = ⊤ ∧
    LinearIndependent R (fun w : FreeMagma X =>
      (MonoidAlgebra.single w 1 : FreeNonUnitalNonAssocAlgebra R X)) ∧
    (∀ n, (MonoidAlgebra.supported R R {w : FreeMagma X | w.length = n} :
        Submodule R (FreeNonUnitalNonAssocAlgebra R X)) =
      Submodule.span R ((fun w : FreeMagma X =>
        (MonoidAlgebra.single w 1 : FreeNonUnitalNonAssocAlgebra R X)) '' {w | w.length = n})) ∧
    DirectSum.IsInternal (fun n : ℕ =>
      (MonoidAlgebra.supported R R {w : FreeMagma X | w.length = n} :
        Submodule R (FreeNonUnitalNonAssocAlgebra R X))) ∧
    (MonoidAlgebra.supported R R {w : FreeMagma X | w.length = 0} :
        Submodule R (FreeNonUnitalNonAssocAlgebra R X)) = ⊥ ∧
    ∀ m n (x y : FreeNonUnitalNonAssocAlgebra R X),
      x ∈ MonoidAlgebra.supported R R {w : FreeMagma X | w.length = m} →
      y ∈ MonoidAlgebra.supported R R {w : FreeMagma X | w.length = n} →
      x * y ∈ MonoidAlgebra.supported R R {w : FreeMagma X | w.length = m + n} := by
  first
  | exact Aliases.AlgebraC.freeNonUnitalNonAssocAlgebra_agreement
      (R := R)
      (f := f)
  | exact Aliases.AlgebraC.freeNonUnitalNonAssocAlgebra_agreement
      (R := R)
      (f := f) ..
  | (apply Aliases.AlgebraC.freeNonUnitalNonAssocAlgebra_agreement <;> assumption)

end AliasAgreement.AlgebraC
