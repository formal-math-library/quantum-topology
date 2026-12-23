import Canon.CategoryTheory.Monoidal.Fusion.ModuleCategory.Dual

open TensorProduct

universe u v w

/-- The underlying `k`-module `(kG)* ⊗ kG` of the twisted quantum double `D^ω G`, the free module
with basis `e(g, x) = δ_g ⊗ x` indexed by `(g, x) ∈ G × G`: the first coordinate `g` indexes the
`(kG)*` factor, the second `x` the `kG` factor. The type depends on `ω`, so that the quasi-Hopf
algebra structure of `D^ω G` can be carried by it. The source's `D^ω G` (over `ℂ`) is this type
for `G` a finite group and `ω` a 3-cocycle `G × G × G → ℂ×`; the definition asks neither, so for
other `G` or `ω` the type is not `D^ω G`, and each statement that needs those hypotheses (or `ω`
normalised, as the counit law does) must carry them; no statement here yet assumes the cocycle
identity. For finite `G`, `dualTensorEquiv` identifies it with `(kG)* ⊗ kG`. Not claimed: that the
maps below satisfy the axioms of a quasi-triangular quasi-Hopf algebra.
See more: Rowell–Wang, Mathematics of topological quantum computing, §6.1.2, unnumbered.
Catalogue: qt-con-drinfeld-quantum-double-of-a-finite-group. -/
def TwistedQuantumDouble (k : Type u) (G : Type v) [CommRing k] (_ω : G × G × G → kˣ) : Type _ :=
  G × G →₀ k

namespace TwistedQuantumDouble

variable {k : Type u} {G : Type v} [CommRing k] (ω : G × G × G → kˣ)

/-- The additive group of `D^ω G`, that of `G × G →₀ k`.
See more: Rowell–Wang, Mathematics of topological quantum computing, §6.1.2, unnumbered.
Catalogue: qt-con-drinfeld-quantum-double-of-a-finite-group. -/
noncomputable instance : AddCommGroup (TwistedQuantumDouble k G ω) :=
  inferInstanceAs (AddCommGroup (G × G →₀ k))

/-- The `k`-module structure of `D^ω G`, that of `G × G →₀ k`.
See more: Rowell–Wang, Mathematics of topological quantum computing, §6.1.2, unnumbered.
Catalogue: qt-con-drinfeld-quantum-double-of-a-finite-group. -/
noncomputable instance : Module k (TwistedQuantumDouble k G ω) :=
  inferInstanceAs (Module k (G × G →₀ k))

/-- The basis `e(g, x) = δ_g ⊗ x` of `D^ω G`.
See more: Rowell–Wang, Mathematics of topological quantum computing, §6.1.2, unnumbered.
Catalogue: qt-con-drinfeld-quantum-double-of-a-finite-group. -/
noncomputable def e : Module.Basis (G × G) k (TwistedQuantumDouble k G ω) :=
  Finsupp.basisSingleOne

variable [Group G] [DecidableEq G]

/-- `θ_g(x, y) = ω(g, x, y) ω(x, y, (xy)⁻¹ g xy) ω(x, x⁻¹ g x, y)⁻¹`.
See more: Rowell–Wang, Mathematics of topological quantum computing, §6.1.2, unnumbered.
Catalogue: qt-con-drinfeld-quantum-double-of-a-finite-group. -/
def theta (g x y : G) : kˣ :=
  ω (g, x, y) * ω (x, y, (x * y)⁻¹ * g * (x * y)) * (ω (x, x⁻¹ * g * x, y))⁻¹

/-- `γ_x(g, h) = ω(g, h, x) ω(x, x⁻¹ g x, x⁻¹ h x) ω(g, x, x⁻¹ h x)⁻¹`.
See more: Rowell–Wang, Mathematics of topological quantum computing, §6.1.2, unnumbered.
Catalogue: qt-con-drinfeld-quantum-double-of-a-finite-group. -/
def gamma (x g h : G) : kˣ :=
  ω (g, h, x) * ω (x, x⁻¹ * g * x, x⁻¹ * h * x) * (ω (g, x, x⁻¹ * h * x))⁻¹

/-- The product of `D^ω G`: `e(g, x) e(h, y) = [g = x h x⁻¹] θ_g(x, y) e(g, xy)`.
See more: Rowell–Wang, Mathematics of topological quantum computing, §6.1.2, unnumbered.
Catalogue: qt-con-drinfeld-quantum-double-of-a-finite-group. -/
noncomputable def mul : TwistedQuantumDouble k G ω →ₗ[k] TwistedQuantumDouble k G ω →ₗ[k]
    TwistedQuantumDouble k G ω :=
  (e ω).constr k fun a => (e ω).constr k fun b =>
    if a.1 = a.2 * b.1 * a.2⁻¹ then (theta ω a.1 a.2 b.2 : k) • e ω (a.1, a.2 * b.2) else 0

variable [Fintype G]

/-- The unit `1 = ∑_g e(g, 1)` of `D^ω G`.
See more: Rowell–Wang, Mathematics of topological quantum computing, §6.1.2, unnumbered.
Catalogue: qt-con-drinfeld-quantum-double-of-a-finite-group. -/
noncomputable def unit : TwistedQuantumDouble k G ω :=
  ∑ g : G, e ω (g, 1)

/-- The counit `ε(e(g, x)) = [g = 1]` of `D^ω G`.
See more: Rowell–Wang, Mathematics of topological quantum computing, §6.1.2, unnumbered.
Catalogue: qt-con-drinfeld-quantum-double-of-a-finite-group. -/
noncomputable def counit : TwistedQuantumDouble k G ω →ₗ[k] k :=
  (e ω).constr k fun a => if a.1 = 1 then 1 else 0

/-- The coproduct `Δ e(g, x) = ∑_{hl = g} γ_x(h, l) e(h, x) ⊗ e(l, x)` of `D^ω G`.
See more: Rowell–Wang, Mathematics of topological quantum computing, §6.1.2, unnumbered.
Catalogue: qt-con-drinfeld-quantum-double-of-a-finite-group. -/
noncomputable def comul :
    TwistedQuantumDouble k G ω →ₗ[k] TwistedQuantumDouble k G ω ⊗[k] TwistedQuantumDouble k G ω :=
  (e ω).constr k fun a => ∑ h : G, (gamma ω a.2 h (h⁻¹ * a.1) : k) •
    e ω (h, a.2) ⊗ₜ e ω (h⁻¹ * a.1, a.2)

/-- The associator `φ = ∑_{g, h, l} ω(g, h, l)⁻¹ e(g, 1) ⊗ (e(h, 1) ⊗ e(l, 1))` of `D^ω G`.
See more: Rowell–Wang, Mathematics of topological quantum computing, §6.1.2, unnumbered.
Catalogue: qt-con-drinfeld-quantum-double-of-a-finite-group. -/
noncomputable def associator :
    TwistedQuantumDouble k G ω ⊗[k] (TwistedQuantumDouble k G ω ⊗[k] TwistedQuantumDouble k G ω) :=
  ∑ g : G, ∑ h : G, ∑ l : G,
    (((ω (g, h, l))⁻¹ : kˣ) : k) • (e ω (g, 1) ⊗ₜ (e ω (h, 1) ⊗ₜ e ω (l, 1)))

/-- The R-matrix `R = ∑_{g, h} e(g, 1) ⊗ e(h, g)` of `D^ω G`.
See more: Rowell–Wang, Mathematics of topological quantum computing, §6.1.2, unnumbered.
Catalogue: qt-con-drinfeld-quantum-double-of-a-finite-group. -/
noncomputable def rMatrix : TwistedQuantumDouble k G ω ⊗[k] TwistedQuantumDouble k G ω :=
  ∑ g : G, ∑ h : G, e ω (g, 1) ⊗ₜ e ω (h, g)

/-- The antipode `S e(g, x) = (θ_{g⁻¹}(x, x⁻¹) γ_x(g, g⁻¹))⁻¹ e(x⁻¹ g⁻¹ x, x⁻¹)` of `D^ω G`
(with `α = 1`).
See more: Rowell–Wang, Mathematics of topological quantum computing, §6.1.2, unnumbered.
Catalogue: qt-con-drinfeld-quantum-double-of-a-finite-group. -/
noncomputable def antipode : TwistedQuantumDouble k G ω →ₗ[k] TwistedQuantumDouble k G ω :=
  (e ω).constr k fun a => (((theta ω a.1⁻¹ a.2 a.2⁻¹ * gamma ω a.2 a.1 a.1⁻¹)⁻¹ : kˣ) : k) •
    e ω (a.2⁻¹ * a.1⁻¹ * a.2, a.2⁻¹)

/-- The element `β = ∑_g ω(g, g⁻¹, g) e(g, 1)` of the quasi-antipode `(S, α, β)` of `D^ω G`
(`α = 1`).
See more: Rowell–Wang, Mathematics of topological quantum computing, §6.1.2, unnumbered.
Catalogue: qt-con-drinfeld-quantum-double-of-a-finite-group. -/
noncomputable def beta : TwistedQuantumDouble k G ω :=
  ∑ g : G, (ω (g, g⁻¹, g) : k) • e ω (g, 1)

end TwistedQuantumDouble

namespace TwistedQuantumDouble

variable {k : Type u} {G : Type v} [CommRing k] (ω : G × G × G → kˣ)

/-- The identification `D^ω G ≅ (kG)* ⊗ kG` for `G` finite, `e(g, x) ↦ δ_g ⊗ x`, where
`δ_g : kG → k` takes the coefficient of `g`.
See more: Rowell–Wang, Mathematics of topological quantum computing, §6.1.2, unnumbered.
Catalogue: qt-con-drinfeld-quantum-double-of-a-finite-group. -/
noncomputable def dualTensorEquiv [Finite G] :
    TwistedQuantumDouble k G ω ≃ₗ[k] Module.Dual k (MonoidAlgebra k G) ⊗[k] MonoidAlgebra k G :=
  (finsuppTensorFinsupp' k G G).symm ≪≫ₗ
    TensorProduct.congr
      (Finsupp.linearEquivFunOnFinite k k G ≪≫ₗ Finsupp.llift k k k G ≪≫ₗ
        (MonoidAlgebra.coeffLinearEquiv (M := G) (S := k) k).dualMap)
      (MonoidAlgebra.coeffLinearEquiv (M := G) (S := k) k).symm

end TwistedQuantumDouble

open scoped CategoryTheory.MonObj CategoryTheory.ComonObj CategoryTheory.HopfObj

namespace CategoryTheory

open MonoidalCategory BraidedCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] (A : C) [HopfObj A]

/-- The commutator `β = μ₄ ∘ (H ⊗ Ψ_{H,H} ⊗ H) ∘ (H ⊗ S ⊗ S ⊗ H) ∘ (Δ ⊗ Δ) : H ⊗ H → H`.
See more: Habiro, Claspers and finite type invariants of links, §8.1, equation (13).
Catalogue: qt-def-braided-commutator-hopf-algebra-in-a-braided-category. -/
def HopfObj.commutator : A ⊗ A ⟶ A :=
  (Δ[A] ⊗ₘ Δ[A]) ⊗≫ (A ◁ ((𝒮[A] ⊗ₘ 𝒮[A]) ≫ (β_ A A).hom)) ▷ A ⊗≫ (μ[A] ⊗ₘ μ[A]) ≫ μ[A]

/-- The cocommutator `γ = (μ ⊗ μ) ∘ (H ⊗ S ⊗ S ⊗ H) ∘ (H ⊗ Ψ_{H,H} ⊗ H) ∘ Δ₄ : H → H ⊗ H`.
See more: Habiro, Claspers and finite type invariants of links, §8.1, equation (14).
Catalogue: qt-def-braided-cocommutator-hopf-algebra-in-a-braided-category. -/
def HopfObj.cocommutator : A ⟶ A ⊗ A :=
  Δ[A] ≫ (Δ[A] ⊗ₘ Δ[A]) ⊗≫ (A ◁ ((β_ A A).hom ≫ (𝒮[A] ⊗ₘ 𝒮[A]))) ▷ A ⊗≫ (μ[A] ⊗ₘ μ[A])

end CategoryTheory
