import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.Multifunctor
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.RingTheory.Support
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.Monoidal.Opposite

universe u v

open CategoryTheory MonoidalCategory

namespace CategoryTheory

/-- `Whit_{≤n}(ĝ_crit–mod)` (`n > 0`): the full subcategory of `Whit(ĝ_crit–mod)` on the objects
whose image under the identification `Φ : Whit(ĝ_crit–mod) ≌ QCoh(Op_Ǧ(D°))` of Corollary 7.8.1
(the oper space taken affine, with ring of functions `A`) is set-theoretically supported on the
closed subscheme `Op^{≤n}_Ǧ = V(opLe n)`, i.e. whose module support lies in the zero locus of
the ideal `opLe n`.
See more: Raskin, W-algebras and Whittaker categories, §7.8, unnumbered.
Catalogue: rt-def-order-n-whittaker-subcategory-critical-level. -/
def whittakerOrderLE {W : Type*} [Category W] {A : Type u} [CommRing A]
    (Φ : W ≌ ModuleCat.{v} A) (opLe : ℕ+ → Ideal A) (n : ℕ+) : ObjectProperty W :=
  fun X => Module.support A (Φ.functor.obj X) ⊆ PrimeSpectrum.zeroLocus (opLe n)

/-- The `*`-Whittaker averaging data on a category `𝒞` acted on by `K = L(N)_{ρ(ω_X),x}`:
`L(N)_{ρ(ω_X),x}` as the filtered union of subgroups `N^α`, the `(H, χ)`-equivariant objects
`𝒞^{H,χ}` (fewer for larger `H`), and for each `α` the averaging functor
`Av^α_{*,(N,χ)} : 𝒞 → 𝒞^{N^α,χ}`, right adjoint to the inclusion.
See more: glc-ii-kac-moody-fle, §9.3.3, unnumbered.
Catalogue: rt-con-whittaker-averaging-functor-3. -/
structure FilteredWhittakerAveraging (𝒞 : Type*) [Category 𝒞] (K : Type*) [Group K]
    (ι : Type*) [Preorder ι] where
  /-- The subgroups `N^α`. -/
  filtration : ι → Subgroup K
  /-- `N^α ⊆ N^{α''}` for `α ≤ α''`. -/
  filtration_mono : Monotone filtration
  /-- The union is filtered. -/
  directed : IsDirected ι (· ≤ ·)
  /-- `L(N)_{ρ(ω_X),x}` is the union of the `N^α`. -/
  exhaustive (g : K) : ∃ α, g ∈ filtration α
  /-- The `(H, χ|_H)`-equivariant objects `𝒞^{H,χ}`. -/
  equivariant : Subgroup K → ObjectProperty 𝒞
  /-- Equivariance for a larger subgroup is stronger. -/
  equivariant_anti : Antitone equivariant
  /-- `Av^α_{*,(N,χ)} : 𝒞 → 𝒞^{N^α,χ}`. -/
  av (α : ι) : 𝒞 ⥤ (equivariant (filtration α)).FullSubcategory
  /-- `Av^α_{*,(N,χ)}` is right adjoint to the inclusion `𝒞^{N^α,χ} ↪ 𝒞`. -/
  adj (α : ι) : (equivariant (filtration α)).ι ⊣ av α

namespace FilteredWhittakerAveraging

variable {𝒞 : Type*} [Category 𝒞] {K : Type*} [Group K] {ι : Type*} [Preorder ι]
  (A : FilteredWhittakerAveraging 𝒞 K ι)

/-- `Av^α_{*,(N,χ)} : 𝒞 → 𝒞^{N^α,χ} ↪ 𝒞`: average, then include.
See more: glc-ii-kac-moody-fle, §9.3.3, unnumbered.
Catalogue: rt-con-whittaker-averaging-functor-3. -/
def averaging (α : ι) : 𝒞 ⥤ 𝒞 := A.av α ⋙ (A.equivariant (A.filtration α)).ι

/-- The natural transformation (9.10) `Av^{α''}_{*,(N,χ)} → Av^α_{*,(N,χ)}` for `N^α ⊆ N^{α''}`:
as `𝒞^{N^{α''},χ} ⊆ 𝒞^{N^α,χ}`, the transpose under `𝒞^{N^α,χ} ⇄ 𝒞` of the counit
`Av^{α''}_{*,(N,χ)} → Id`, followed by the inclusion.
See more: glc-ii-kac-moody-fle, §9.3.3, unnumbered.
Catalogue: rt-con-whittaker-averaging-functor-3. -/
def averagingComparison {α α'' : ι} (h : α ≤ α'') :
    A.av α'' ⋙ (A.equivariant (A.filtration α'')).ι ⟶
      A.av α ⋙ (A.equivariant (A.filtration α)).ι :=
  Functor.whiskerRight
    (Functor.whiskerLeft (A.av α'' ⋙ ObjectProperty.ιOfLE
        (A.equivariant_anti (A.filtration_mono h))) (A.adj α).unit ≫
      Functor.whiskerRight (A.adj α'').counit (A.av α))
    (A.equivariant (A.filtration α)).ι

end FilteredWhittakerAveraging

namespace MonoidalCategory

open MonoidalLeftAction MonoidalRightAction MonoidalOpposite

/-- The Whittaker coefficient functor (E.38) of a factorization category `𝒜` with a
critical-level `L(G)_{ρ(ω_X)}`-action, at a point. `Sph_G` (`𝒮`) acts on
`D-mod_crit(Gr_{G,ρ(ω_X)})` (`Gr`) and on `Whit_*(G)` (`Ws`) on the right and on `Sph(𝒜)`
(`SphA`) on the left. The naturally defined functor
`act : D-mod_crit(Gr_{G,ρ(ω_X)}) ⊗_{Sph_G} Sph(𝒜) → 𝒜` is the bifunctor `act` with its balancing
`actBal : act(F ⊙ᵣ S, N) ≅ act(F, S ⊙ₗ N)`, natural and coherent. `p`, `pA` are the projections to
the `(N, χ)`-coinvariants `Whit_*(G)` and `Whit_*(𝒜)` (`WA`), `p` being `Sph_G`-linear. (E.38) is
the functor `Whit_*(G) ⊗_{Sph_G} Sph(𝒜) → Whit_*(𝒜)` induced by `act`: a bifunctor `coeff` with a
balancing `coeff(M ⊙ᵣ S, N) ≅ coeff(M, S ⊙ₗ N)`, natural and coherent, and an isomorphism
`fac : coeff(p F, N) ≅ pA(act(F, N))` carrying the balancing of `coeff` at `p F` (through the
linearity `p F ⊙ᵣ S ≅ p(F ⊙ᵣ S)`) to `pA(actBal)`.
See more: glc-ii-kac-moody-fle, §E.10.5, unnumbered.
Catalogue: rt-con-whittaker-coefficient-functors-sph-g-module-category-critica. -/
structure WhittakerCoefficient (𝒮 : Type*) [Category 𝒮] [MonoidalCategory 𝒮]
    {Gr SphA 𝒜 Ws WA : Type*} [Category Gr] [Category SphA] [Category 𝒜] [Category Ws]
    [Category WA] [MonoidalRightAction 𝒮 Gr] [MonoidalLeftAction 𝒮 SphA]
    [MonoidalRightAction 𝒮 Ws] (act : Gr ⥤ SphA ⥤ 𝒜)
    (actBal : bifunctorComp₁₂ (MonoidalRightAction.curriedAction 𝒮 Gr).flip act ≅
      bifunctorComp₂₃ act (MonoidalLeftAction.curriedAction 𝒮 SphA))
    (p : Gr ⥤ Ws) [p.RightLinear 𝒮] (pA : 𝒜 ⥤ WA) where
  /-- The balancing of `act` is compatible with the associators of the two actions. -/
  actBal_assoc (F : Gr) (S T : 𝒮) (N : SphA) :
    ((actBal.hom.app F).app (S ⊗ T)).app N =
      (act.map (αᵣ F S T).hom).app N ≫ ((actBal.hom.app (F ⊙ᵣ S)).app T).app N ≫
        ((actBal.hom.app F).app S).app (T ⊙ₗ N) ≫ (act.obj F).map (αₗ S T N).inv
  /-- The balancing of `act` is compatible with the unitors of the two actions. -/
  actBal_unit (F : Gr) (N : SphA) : ((actBal.hom.app F).app (𝟙_ 𝒮)).app N =
    (act.map (ρᵣ[𝒮] F).hom).app N ≫ (act.obj F).map (λₗ[𝒮] N).inv
  /-- The functor (E.38), `Whit_*(G) × Sph(𝒜) → Whit_*(𝒜)`. -/
  coeff : Ws ⥤ SphA ⥤ WA
  /-- The balancing `coeff(M ⊙ᵣ S, N) ≅ coeff(M, S ⊙ₗ N)`. -/
  balancing : bifunctorComp₁₂ (MonoidalRightAction.curriedAction 𝒮 Ws).flip coeff ≅
    bifunctorComp₂₃ coeff (MonoidalLeftAction.curriedAction 𝒮 SphA)
  /-- The balancing is compatible with the associators of the two actions. -/
  balancing_assoc (M : Ws) (S T : 𝒮) (N : SphA) :
    ((balancing.hom.app M).app (S ⊗ T)).app N =
      (coeff.map (αᵣ M S T).hom).app N ≫ ((balancing.hom.app (M ⊙ᵣ S)).app T).app N ≫
        ((balancing.hom.app M).app S).app (T ⊙ₗ N) ≫ (coeff.obj M).map (αₗ S T N).inv
  /-- The balancing is compatible with the unitors of the two actions. -/
  balancing_unit (M : Ws) (N : SphA) : ((balancing.hom.app M).app (𝟙_ 𝒮)).app N =
    (coeff.map (ρᵣ[𝒮] M).hom).app N ≫ (coeff.obj M).map (λₗ[𝒮] N).inv
  /-- (E.38) is induced by `act`: `coeff(p F, N) ≅ pA(act(F, N))`. -/
  fac : p ⋙ coeff ≅ act ⋙ (Functor.whiskeringRight SphA 𝒜 WA).obj pA
  /-- `fac` intertwines the balancings: the balancing of `coeff` at `p F`, transported along
  `μᵣ : p F ⊙ᵣ S ⟶ p(F ⊙ᵣ S)`, is `pA(actBal)`. -/
  fac_balancing (F : Gr) (S : 𝒮) (N : SphA) :
    ((balancing.hom.app (p.obj F)).app S).app N ≫ (fac.hom.app F).app (S ⊙ₗ N) =
      (coeff.map (Functor.LaxRightLinear.μᵣ p F S)).app N ≫ (fac.hom.app (F ⊙ᵣ S)).app N ≫
        pA.map (((actBal.hom.app F).app S).app N)

/-- The functor (E.39) `Sph(𝒜) → Whit_!(G) ⊗ Whit_*(𝒜)` dual to (E.38): with
`Whit_!(G) ⊗ Whit_*(𝒜) = Fun(Whit_*(G), Whit_*(𝒜))` (as `Whit_*(G)^∨ = Whit_!(G)`), the curried
`N ↦ coeff(-, N)`.
See more: glc-ii-kac-moody-fle, §E.10.5, unnumbered.
Catalogue: rt-con-whittaker-coefficient-functors-sph-g-module-category-critica. -/
def WhittakerCoefficient.coeffDual {𝒮 : Type*} [Category 𝒮] [MonoidalCategory 𝒮]
    {Gr SphA 𝒜 Ws WA : Type*} [Category Gr] [Category SphA] [Category 𝒜] [Category Ws]
    [Category WA] [MonoidalRightAction 𝒮 Gr] [MonoidalLeftAction 𝒮 SphA]
    [MonoidalRightAction 𝒮 Ws] {act : Gr ⥤ SphA ⥤ 𝒜}
    {actBal : bifunctorComp₁₂ (MonoidalRightAction.curriedAction 𝒮 Gr).flip act ≅
      bifunctorComp₂₃ act (MonoidalLeftAction.curriedAction 𝒮 SphA)}
    {p : Gr ⥤ Ws} [p.RightLinear 𝒮] {pA : 𝒜 ⥤ WA}
    (W : WhittakerCoefficient 𝒮 act actBal p pA) : SphA ⥤ Ws ⥤ WA :=
  W.coeff.flip

/-- The actions of `Sph_{G,ρ(ω_X)}` (`𝒮`) on `Whit_!(G)` (`Wl`) and `Whit_*(G)` (`Ws`) (the
instances) are compatible with the duality `(Whit_!(G))^∨ ≃ Whit_*(G)` of (1.7), recorded by its
evaluation pairing `pairing : Whit_!(G) × Whit_*(G) → Vect` (`V`), which is a duality in its
pointwise shadow: `N ↦ ⟨-, N⟩`, `Whit_*(G) → Fun(Whit_!(G), V)`, is fully faithful. Compatibility
is `⟨M, S ⋆ N⟩ ≅ ⟨σ(S) ⋆ M, N⟩`, natural and coherent with the associators and unitors of the two
actions, for the involution `σ` of `Sph_G` of §1.5.4 that passes between left and right modules:
`σ` is anti-monoidal, a monoidal functor `𝒮 ⥤ 𝒮ᴹᵒᵖ` (`σ(S ⊗ T) ≅ σ(T) ⊗ σ(S)`, `σ(𝟙) ≅ 𝟙`). They
are also compatible with `Θ_{Whit(G)} : Whit_*(G) → Whit_!(G)`, which is `Sph_G`-linear.
See more: glc-ii-kac-moody-fle, §1.5.7, equation (1.7).
Catalogue: rt-con-sphg-acts-whittaker-categories-compatibly-duality. -/
structure SphericalWhittakerAction (𝒮 : Type*) [Category 𝒮] [MonoidalCategory 𝒮]
    {Wl Ws V : Type*} [Category Wl] [Category Ws] [Category V] [MonoidalLeftAction 𝒮 Wl]
    [MonoidalLeftAction 𝒮 Ws] (σ : 𝒮 ⥤ 𝒮ᴹᵒᵖ) [σ.Monoidal] (pairing : Wl ⥤ Ws ⥤ V)
    (theta : Ws ⥤ Wl) where
  /-- The pairing is a duality: `N ↦ ⟨-, N⟩` is fully faithful (the pointwise shadow of
  `(Whit_!(G))^∨ ≃ Whit_*(G)`). -/
  pairing_fullyFaithful : pairing.flip.FullyFaithful
  /-- `⟨M, S ⋆ N⟩ ≅ ⟨σ(S) ⋆ M, N⟩`, natural in `M`, `S` and `N`. -/
  pairingIso : bifunctorComp₂₃ pairing (MonoidalLeftAction.curriedAction 𝒮 Ws) ≅
    bifunctorComp₁₂ (σ ⋙ unmopFunctor 𝒮 ⋙ MonoidalLeftAction.curriedAction 𝒮 Wl).flip pairing
  /-- `pairingIso` is compatible with the associators, through `σ(T) ⊗ σ(S) ⟶ σ(S ⊗ T)`. -/
  pairingIso_assoc (M : Wl) (S T : 𝒮) (N : Ws) :
    ((pairingIso.hom.app M).app (S ⊗ T)).app N =
      (pairing.obj M).map (αₗ S T N).hom ≫ ((pairingIso.hom.app M).app S).app (T ⊙ₗ N) ≫
        ((pairingIso.hom.app (unmop (σ.obj S) ⊙ₗ M)).app T).app N ≫
        (pairing.map ((αₗ (unmop (σ.obj T)) (unmop (σ.obj S)) M).inv ≫
          (Functor.LaxMonoidal.μ σ S T).unmop ⊵ₗ M)).app N
  /-- `pairingIso` is compatible with the unitors, through `𝟙 ⟶ σ(𝟙)`. -/
  pairingIso_unit (M : Wl) (N : Ws) :
    ((pairingIso.hom.app M).app (𝟙_ 𝒮)).app N =
      (pairing.obj M).map (λₗ[𝒮] N).hom ≫
        (pairing.map ((λₗ[𝒮] M).inv ≫ (Functor.LaxMonoidal.ε σ).unmop ⊵ₗ M)).app N
  /-- `Θ_{Whit(G)}` is `Sph_G`-linear. -/
  thetaLinear : theta.LeftLinear 𝒮

end MonoidalCategory

end CategoryTheory
