import Canon.RepresentationTheory.GeometricLanglands.KacMoody.Point
import Canon.Algebra.Lie.Loop.Basic

noncomputable section

universe u v w

open scoped TensorProduct
open LieModule LieModule.Cohomology

namespace LieAlgebra

variable {K : Type u} {L : Type v} [Field K] [LieRing L] [LieAlgebra K L] (H : LieSubalgebra K L)

/-- The root space `𝔫_α = {x ∈ 𝔫 | [h, x] = α(h) x for all h ∈ 𝔥}` of a subalgebra `𝔫` (e.g.
`𝔫_±`) with respect to `𝔥 = H`, `α ∈ 𝔥*`: the intersection of `𝔫` with the weight space of `α`.
See more: Frenkel, *Langlands correspondence for loop groups*, §A.3, prose.
Catalogue: rt-def-root-space-decomposition. -/
def rootSpaceIn (n : LieSubalgebra K L) (α : Module.Dual K H) : Submodule K L :=
  n.toSubmodule ⊓ (weightSpace L (α : H → K) : Submodule K L)

/-- The roots of `𝔫` with respect to `𝔥`: the non-zero `α ∈ 𝔥*` with `𝔫_α ≠ 0`. The positive
roots are `Δ₊ = rootsIn H 𝔫₊`, the negative roots `Δ₋ = rootsIn H 𝔫₋`.
See more: Frenkel, *Langlands correspondence for loop groups*, §A.3, prose.
Catalogue: rt-def-root-space-decomposition. -/
def rootsIn (n : LieSubalgebra K L) : Set (Module.Dual K H) :=
  {α | α ≠ 0 ∧ rootSpaceIn H n α ≠ ⊥}

/-- The set `Δ'₀` of positive roots (roots of `𝔫₊`) whose root space in `𝔭` is zero, i.e. the
roots of `𝔫₊` that do not occur in the root space decomposition of the parabolic subalgebra `𝔭`.
See more: Frenkel, *Langlands correspondence for loop groups*, §6.3.2, unnumbered, prose.
Catalogue: rt-con-weyl-algebra-g-p-fock-representation-mg-p. -/
def parabolicComplementRoots (n p : LieSubalgebra K L) : Set (Module.Dual K H) :=
  {α | α ∈ rootsIn H n ∧ rootSpaceIn H p α = ⊥}

/-- A coordinate system `y : k[y_α]_{α ∈ Φ₊} ≃ Fun N₊` is homogeneous for the `𝔥`-action `act` on
`A = Fun N₊` by derivations if each `y_α` is a weight vector of weight `-α`:
`h · y_α = -α(h) y_α`. The action of the source is the derivative of the action of the torus on the
big cell `N₊` of the flag variety, `(h · f)(n) = d/dε f((1 - εh) n (1 + εh))` at `ε = 0`, hence the
sign. Here `A`, `act` and the family of roots are arguments, and nothing is asked of them.
See more: Frenkel, *Langlands correspondence for loop groups*, §5.2.1, unnumbered, prose.
Catalogue: rt-def-homogeneous-coordinate-system-n. -/
def IsHomogeneousCoordinates {𝔥 : Type*} [AddCommGroup 𝔥] [Module K 𝔥] {A : Type w} [CommRing A]
    [Algebra K A] {ι : Type*} (act : 𝔥 →ₗ[K] Derivation K A A) (root : ι → Module.Dual K 𝔥)
    (y : MvPolynomial ι K ≃ₐ[K] A) : Prop :=
  ∀ (h : 𝔥) (α : ι), act h (y (MvPolynomial.X α)) = -root α h • y (MvPolynomial.X α)

namespace FormalLoopAlgebra

variable (K) (g : Type v) [LieRing g] [LieAlgebra K g]

/-- `(f ⊗ ξ, h ⊗ A) ↦ Res_{t=0}(f h dt) ξ(A)` on `𝔤*((t)) × 𝔤((t))`.
See more: Frenkel, *Langlands correspondence for loop groups*, §3.3.3, p. 79, prose, unnumbered.
Catalogue: rt-con-residue-pairing-identifying-dual-g-g-t-g-t-dt. -/
def loopDualPairing :
    LaurentSeries K ⊗[K] Module.Dual K g →ₗ[K] LaurentSeries K ⊗[K] g →ₗ[K] K :=
  (TensorProduct.map₂ (residueProductForm K)
    (LinearMap.id : Module.Dual K g →ₗ[K] Module.Dual K g)).compr₂
      (TensorProduct.lid K K).toLinearMap

/-- The residue pairing `⟨φ(t)dt, A(t)⟩ = Res_{t=0}⟨φ(t), A(t)⟩dt` between `𝔤*[[t]]dt` (with `dt`
trivialised by the coordinate `t`) and `𝔤((t))/𝔤[[t]]`; it vanishes on `𝔤[[t]]`.
See more: Frenkel, *Langlands correspondence for loop groups*, §3.3.3, p. 79, prose, unnumbered.
Catalogue: rt-con-residue-pairing-identifying-dual-g-g-t-g-t-dt. -/
def residueDualPairing : PowerSeries K ⊗[K] Module.Dual K g →ₗ[K]
    (LaurentSeries K ⊗[K] g) ⧸ (positivePart K g).toSubmodule →ₗ[K] K :=
  let ι := (IsScalarTower.toAlgHom K (PowerSeries K) (LaurentSeries K)).toLinearMap
  ((positivePart K g).toSubmodule.liftQ
    ((loopDualPairing K g).comp (TensorProduct.map ι LinearMap.id)).flip (by
      rintro _ ⟨x, rfl⟩
      rw [LinearMap.mem_ker]
      induction x using TensorProduct.induction_on with
      | zero => exact map_zero _
      | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
      | tmul p A =>
        refine LinearMap.ext fun φ => ?_
        induction φ using TensorProduct.induction_on with
        | zero => simp only [map_zero]
        | add x y hx hy =>
          rw [map_add, hx, hy, LinearMap.zero_apply, LinearMap.zero_apply, LinearMap.zero_apply,
            add_zero]
        | tmul q ξ =>
          have h : LaurentSeries.residue K (ι q * ι p) = 0 := by
            change HahnSeries.coeff ((q : LaurentSeries K) * (p : LaurentSeries K)) (-1) = 0
            rw [← PowerSeries.coe_mul, PowerSeries.coeff_coe, if_pos (by norm_num)]
          change TensorProduct.lid K K (residueProductForm K (ι q) (ι p) ⊗ₜ ξ A) = 0
          rw [TensorProduct.lid_tmul, show residueProductForm K (ι q) (ι p) =
            LaurentSeries.residue K (ι q * ι p) from rfl, h, zero_smul])).flip

end FormalLoopAlgebra

end LieAlgebra

/-- The relations (5.3-3) of the Weyl algebra on `a_{α,n}` (`Sum.inl (α, n)`) and `a*_{α,n}`
(`Sum.inr (α, n)`): `[a_{α,n}, a*_{β,m}] = δ_{αβ} δ_{n,-m}`, `[a, a] = [a*, a*] = 0`.
See more: Frenkel, *Langlands correspondence for loop groups*, §6.3.2, unnumbered, prose.
Catalogue: rt-con-weyl-algebra-g-p-fock-representation-mg-p. -/
inductive LoopWeylAlgebra.Rel (K : Type u) [Field K] (ι : Type v) :
    FreeAlgebra K ((ι × ℤ) ⊕ (ι × ℤ)) → FreeAlgebra K ((ι × ℤ) ⊕ (ι × ℤ)) → Prop
  | a_aStar_self (α : ι) (n m : ℤ) :
      Rel K ι (FreeAlgebra.ι K (.inl (α, n)) * FreeAlgebra.ι K (.inr (α, m)) -
        FreeAlgebra.ι K (.inr (α, m)) * FreeAlgebra.ι K (.inl (α, n))) (if n + m = 0 then 1 else 0)
  | a_aStar_ne (α β : ι) (h : α ≠ β) (n m : ℤ) :
      Rel K ι (FreeAlgebra.ι K (.inl (α, n)) * FreeAlgebra.ι K (.inr (β, m)) -
        FreeAlgebra.ι K (.inr (β, m)) * FreeAlgebra.ι K (.inl (α, n))) 0
  | same (x y : (ι × ℤ) ⊕ (ι × ℤ)) (h : x.isLeft = y.isLeft) :
      Rel K ι (FreeAlgebra.ι K x * FreeAlgebra.ι K y) (FreeAlgebra.ι K y * FreeAlgebra.ι K x)

/-- The Weyl algebra `A` with generators `a_{α,n}`, `a*_{α,n}` (`α ∈ ι`, `n ∈ ℤ`) and relations
(5.3-3); `A_{𝔤,𝔭}` for `ι = Δ'₀`, `A_𝔤` for `ι = Δ₊`.
See more: Frenkel, *Langlands correspondence for loop groups*, §6.3.2, unnumbered, prose.
Catalogue: rt-con-weyl-algebra-g-p-fock-representation-mg-p. -/
abbrev LoopWeylAlgebra (K : Type u) [Field K] (ι : Type v) : Type _ :=
  RingQuot (LoopWeylAlgebra.Rel K ι)

namespace LoopWeylAlgebra

variable (K : Type u) [Field K] {ι : Type v}

/-- The generator `a_{α,n}` (`Sum.inl (α, n)`) or `a*_{α,n}` (`Sum.inr (α, n)`).
See more: Frenkel, *Langlands correspondence for loop groups*, §6.3.2, unnumbered, prose.
Catalogue: rt-con-weyl-algebra-g-p-fock-representation-mg-p. -/
def gen (x : (ι × ℤ) ⊕ (ι × ℤ)) : LoopWeylAlgebra K ι :=
  RingQuot.mkAlgHom K (Rel K ι) (FreeAlgebra.ι K x)

/-- The left ideal `A·S` annihilating the generating vector `|0⟩` of a module with `x|0⟩ = 0` for
the generators `x ∈ S`.
See more: Frenkel, *Langlands correspondence for loop groups*, §6.3.2, unnumbered, prose.
Catalogue: rt-con-weyl-algebra-g-p-fock-representation-mg-p. -/
def vacuumIdeal (S : Set ((ι × ℤ) ⊕ (ι × ℤ))) :
    Submodule (LoopWeylAlgebra K ι) (LoopWeylAlgebra K ι) :=
  Submodule.span _ (gen K '' S)

/-- The module `A/A·S` generated by a vector `|0⟩` subject to `x|0⟩ = 0` for `x ∈ S`.
See more: Frenkel, *Langlands correspondence for loop groups*, §6.3.2, unnumbered, prose.
Catalogue: rt-con-weyl-algebra-g-p-fock-representation-mg-p. -/
abbrev VacuumModule (S : Set ((ι × ℤ) ⊕ (ι × ℤ))) : Type _ :=
  LoopWeylAlgebra K ι ⧸ vacuumIdeal K S

variable (ι) in
/-- The Fock annihilators: `a_{α,n}` for `n ≥ 0` and `a*_{α,n}` for `n > 0`.
See more: Frenkel, *Langlands correspondence for loop groups*, §6.3.2, unnumbered, prose.
Catalogue: rt-con-weyl-algebra-g-p-fock-representation-mg-p. -/
def fockAnnihilators : Set ((ι × ℤ) ⊕ (ι × ℤ)) :=
  {x | Sum.elim (fun p : ι × ℤ => 0 ≤ p.2) (fun p => 0 < p.2) x}

variable (ι) in
/-- The Fock representation `M` of `A`: generated by `|0⟩` with `a_{α,n}|0⟩ = 0` for `n ≥ 0` and
`a*_{α,n}|0⟩ = 0` for `n > 0`; `M_{𝔤,𝔭}` for `ι = Δ'₀`, `M_𝔤` for `ι = Δ₊`.
See more: Frenkel, *Langlands correspondence for loop groups*, §6.3.2, unnumbered, prose.
Catalogue: rt-con-weyl-algebra-g-p-fock-representation-mg-p. -/
abbrev FockModule : Type _ := VacuumModule K (fockAnnihilators ι)

/-- The annihilators of `|0⟩_w`: `a_{α,n}`, `a*_{α,n}` for `n > 0`; `a_{α,0}` for
`α ∈ Δ₊ ∩ w⁻¹(Δ₊)`; `a*_{α,0}` for `α ∈ Δ₊ ∩ w⁻¹(Δ₋)`, i.e. `-w(α) ∈ Δ₊`.
See more: Frenkel, *Langlands correspondence for loop groups*, §9.5.1, unnumbered, p. 283, prose.
Catalogue: rt-def-w-twisted-fock-module-mg-w-weyl-algebra-ag. -/
def twistedFockAnnihilators {V : Type*} [AddCommGroup V] [Module K V] (pos : Set V)
    (w : Module.End K V) : Set ((pos × ℤ) ⊕ (pos × ℤ)) :=
  {x | Sum.elim (fun p : pos × ℤ => 0 < p.2 ∨ (p.2 = 0 ∧ w p.1 ∈ pos))
    (fun p => 0 < p.2 ∨ (p.2 = 0 ∧ -w p.1 ∈ pos)) x}

/-- The `w`-twisted Fock module `M_𝔤^w` of `A_𝔤` (`Δ₊ = pos ⊂ 𝔥*`, `w ∈ W` acting on `𝔥*`):
generated by `|0⟩_w` with the twisted annihilation conditions `twistedFockAnnihilators`.
See more: Frenkel, *Langlands correspondence for loop groups*, §9.5.1, unnumbered, p. 283, prose.
Catalogue: rt-def-w-twisted-fock-module-mg-w-weyl-algebra-ag. -/
abbrev TwistedFockModule {V : Type*} [AddCommGroup V] [Module K V] (pos : Set V)
    (w : Module.End K V) : Type _ :=
  VacuumModule K (twistedFockAnnihilators K pos w)

end LoopWeylAlgebra

namespace LieAlgebra

variable {K : Type u} {L : Type v} [Field K] [LieRing L] [LieAlgebra K L]

/-- `F_𝔤`: the tensor product of the `βγ` systems labelled by the positive roots
`Δ₊ = rootsIn H 𝔫₊`, as the Fock module of `A_𝔤` (`β_α = a_α`, `γ_α = a*_α`).
See more: Frenkel, *Lectures on the Langlands program and conformal field theory*, §8.6, unnumbered.
Catalogue: rt-con-free-field-data-general-simple-lie-algebra-fg-0. -/
abbrev BetaGammaFock (H n : LieSubalgebra K L) : Type _ :=
  LoopWeylAlgebra.FockModule K (rootsIn H n)

variable (K) (𝔥 : Type v) [AddCommGroup 𝔥] [Module K 𝔥] [CharZero K]

/-- The cocycle `(λ̌ ⊗ f, μ̌ ⊗ g) ↦ κ₀(λ̌, μ̌) Res(f dg)` of `ĥ` on the abelian `𝔥((t))`.
See more: Frenkel, *Lectures on the Langlands program and conformal field theory*, §8.6, unnumbered.
Catalogue: rt-con-free-field-data-general-simple-lie-algebra-fg-0. -/
def cartanHeisenbergCocycle (κ₀ : LinearMap.BilinForm K (AbelianLie 𝔥)) (hκ : κ₀.IsSymm) :
    twoCocycle K (LaurentSeries K ⊗[K] AbelianLie 𝔥)
      (TrivialLieModule K (LaurentSeries K ⊗[K] AbelianLie 𝔥) K) :=
  pointKacMoodyCocycle K (AbelianLie 𝔥) AlgEquiv.refl (-κ₀) (fun _ _ _ => by
    change (-κ₀) 0 _ = -(-κ₀) _ 0
    rw [map_zero, LinearMap.zero_apply, map_zero, neg_zero])
    (LinearMap.BilinForm.isSymm_neg.mpr hκ)

/-- The Heisenberg algebra `ĥ = 𝔥((t)) ⊕ K·1`, `[λ̌ ⊗ f, μ̌ ⊗ g] = κ₀(λ̌, μ̌) Res(f dg)·1`, i.e.
`[b_n(λ̌), b_m(μ̌)] = -n κ₀(λ̌, μ̌) δ_{n,-m}`: `AffineKacMoodyAt` of the abelian `𝔥` at `-κ₀`.
See more: Frenkel, *Lectures on the Langlands program and conformal field theory*, §8.6, unnumbered.
Catalogue: rt-con-free-field-data-general-simple-lie-algebra-fg-0. -/
abbrev CartanHeisenberg (κ₀ : LinearMap.BilinForm K (AbelianLie 𝔥)) (hκ : κ₀.IsSymm) : Type _ :=
  ofTwoCocycle (cartanHeisenbergCocycle K 𝔥 κ₀ hκ)

/-- The left ideal of `U(ĥ)` generated by `𝔥[[t]]` and `1 - 1` (the central element minus one).
See more: Frenkel, *Lectures on the Langlands program and conformal field theory*, §8.6, unnumbered.
Catalogue: rt-con-free-field-data-general-simple-lie-algebra-fg-0. -/
def cartanFockIdeal (κ₀ : LinearMap.BilinForm K (AbelianLie 𝔥)) (hκ : κ₀.IsSymm) :
    Submodule (UniversalEnvelopingAlgebra K (CartanHeisenberg K 𝔥 κ₀ hκ))
      (UniversalEnvelopingAlgebra K (CartanHeisenberg K 𝔥 κ₀ hκ)) :=
  Submodule.span _ ((fun x => UniversalEnvelopingAlgebra.ι K
      (ofProd (cartanHeisenbergCocycle K 𝔥 κ₀ hκ) (x, 0))) ''
        (FormalLoopAlgebra.positivePart K (AbelianLie 𝔥) : Set _) ∪
    {UniversalEnvelopingAlgebra.ι K (ofProd (cartanHeisenbergCocycle K 𝔥 κ₀ hκ)
      (0, (TrivialLieModule.equiv K _ K).symm 1)) - 1})

/-- The Fock representation `π₀(𝔤)` of `ĥ`: generated by `|0⟩` with `𝔥[[t]]·|0⟩ = 0` (the modes
`b_n(λ̌)`, `n ≥ 0`, of `λ̌·∂φ(z)`) and `1` acting by `1`, as `U(ĥ)/U(ĥ)·(𝔥[[t]] + (1 - 1))`.
See more: Frenkel, *Lectures on the Langlands program and conformal field theory*, §8.6, unnumbered.
Catalogue: rt-con-free-field-data-general-simple-lie-algebra-fg-0. -/
abbrev CartanFock (κ₀ : LinearMap.BilinForm K (AbelianLie 𝔥)) (hκ : κ₀.IsSymm) : Type _ :=
  UniversalEnvelopingAlgebra K (CartanHeisenberg K 𝔥 κ₀ hκ) ⧸ cartanFockIdeal K 𝔥 κ₀ hκ

end LieAlgebra
