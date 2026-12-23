import Canon.Lemmas.ComplementaryLemmas.HeisenbergDouble.MarkedTorus
import Canon.Lemmas.ComplementaryLemmas.HeisenbergDouble.Representations
import Canon.Skein.Stated.QuantumModuli
import Canon.Skein.Surface.SimpleDiagram.Sanity

noncomputable section

open Set unitInterval CategoryTheory
open scoped Manifold MatrixGroups TensorProduct

namespace Matrix.SpecialLinearGroup

variable (k : Type*) [Field k]

/-- The Weyl element `w = [[0, 1], [-1, 0]]`. -/
def weylSL : SL(2, k) := ⟨!![0, 1; -1, 0], by simp [Matrix.det_fin_two_of]⟩

/-- `s = [[0, 1], [-1, 1]]`: `a = 0` but `d ≠ 0`. -/
def skewSL : SL(2, k) := ⟨!![0, 1; -1, 1], by simp [Matrix.det_fin_two_of]⟩

/-- The identity lies in the big cell `SL₂⁰ = B⁻B⁺`. -/
theorem one_mem_bruhatBigCell : (1 : SL(2, k)) ∈ bruhatBigCell k := by
  simp only [bruhatBigCell, Fin.isValue, ne_eq, mem_ofPred_eq, coe_one, one_apply_eq, one_ne_zero,
    not_false_eq_true]

/-- `w` lies in the small cell `SL₂¹ = B⁻wB⁺` and not in the big cell. -/
theorem weylSL_mem_bruhatSmallCell :
    weylSL k ∈ bruhatSmallCell k ∧ weylSL k ∉ bruhatBigCell k := by
  show (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) k) 0 0 = 0 ∧
    ¬ (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) k) 0 0 ≠ 0
  simp only [Fin.isValue, of_apply, cons_val', cons_val_zero, cons_val_fin_one, ne_eq,
    not_true_eq_false, not_false_eq_true, and_self]

/-- The cells are cut out by `a`, not `d`: `[[0, 1], [-1, 1]]` is in `SL₂¹`, not in `SL₂⁰`. -/
theorem skewSL_mem_bruhatSmallCell :
    skewSL k ∈ bruhatSmallCell k ∧ skewSL k ∉ bruhatBigCell k := by
  show (!![0, 1; -1, 1] : Matrix (Fin 2) (Fin 2) k) 0 0 = 0 ∧
    ¬ (!![0, 1; -1, 1] : Matrix (Fin 2) (Fin 2) k) 0 0 ≠ 0
  simp only [Fin.isValue, of_apply, cons_val', cons_val_zero, cons_val_fin_one, ne_eq,
    not_true_eq_false, not_false_eq_true, and_self]

/-- `SL₂ = SL₂⁰ ⊔ SL₂¹`: the small cell is the complement of the big cell. -/
theorem compl_bruhatBigCell : (bruhatBigCell k)ᶜ = bruhatSmallCell k := by
  ext g
  simp only [bruhatBigCell, Fin.isValue, ne_eq, mem_compl_iff, mem_ofPred_eq, not_not,
    bruhatSmallCell]

end Matrix.SpecialLinearGroup

namespace ArcMarkedSurface

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓝 : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {S : ArcMarkedSurface 𝓝 F} [FiniteDimensional ℝ E]
  [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F] [SecondCountableTopology F]
  [Fact (Module.finrank ℝ E = 2)]
  {o : ManifoldOrientation (𝓝.prod (𝓡∂ 1)) (F × Icc (-1 : ℝ) 1)} {k : Type*} [Field k]

/-- The loop `α_∂` meets the basepoint of every edge on its boundary component. -/
theorem BoundaryHolonomy.exists_basepoint_mem {a : S.FundamentalGroupoid}
    (α : S.BoundaryHolonomy o a) {b : S.Edge}
    (hb : S.basepoint b ∈ connectedComponentIn (𝓝.boundary F) (S.basepoint a)) :
    ∃ δ : Path (S.basepoint a) (S.basepoint a), pathClass δ = α.1 ∧ S.basepoint b ∈ range δ := by
  obtain ⟨δ, hδ, hr, -⟩ := α.2
  exact ⟨δ, hδ, hr ▸ hb⟩

/-- The loop `α_∂` is not constant: it has left `v_a` at time `½`. -/
theorem BoundaryHolonomy.exists_ne_basepoint {a : S.FundamentalGroupoid}
    (α : S.BoundaryHolonomy o a) :
    ∃ δ : Path (S.basepoint a) (S.basepoint a), pathClass δ = α.1 ∧ δ
        (⟨1 / 2, by norm_num, by norm_num⟩ : I) ≠ S.basepoint a := by
  obtain ⟨δ, hδ, -, hinj, -⟩ := α.2
  refine ⟨δ, hδ, fun h => ?_⟩
  have h₁ : ((⟨1 / 2, by norm_num, by norm_num⟩ : I) : I) ∈ Iio 1 := by
    show ((⟨1 / 2, by norm_num, by norm_num⟩ : I) : I) < 1
    rw [← Subtype.coe_lt_coe]
    norm_num
  have h₀ : (0 : I) ∈ Iio 1 := by
    show (0 : I) < 1
    rw [← Subtype.coe_lt_coe]
    norm_num
  have := congrArg Subtype.val (hinj h₁ h₀ (h.trans δ.source.symm))
  norm_num at this

/-- `µ(ρ) ρ(α_∂⁻¹) = 1`: `µ` evaluates `ρ` on the class `α.1` itself, not on its inverse. This
holds for every morphism in place of `α.1`, so it does not decide between `α_∂` and `α_∂⁻¹`; that
direction is fixed by `IsBoundaryHolonomy`. -/
theorem momentMap_mul_map_inv {a : S.FundamentalGroupoid} (α : S.BoundaryHolonomy o a)
    (ρ : S.FundamentalGroupoid ⥤ SingleObj SL(2, k)) :
    momentMap α ρ * ρ.map (Groupoid.inv α.1) = 1 := by
  show ρ.map (Groupoid.inv α.1) ≫ ρ.map α.1 = 𝟙 _
  rw [← ρ.map_comp, Groupoid.inv_comp, ρ.map_id]

/-- Gauge equivariance: a gauge transformation `η : ρ ≅ ρ'` conjugates `µ` by `η_a`. -/
theorem momentMap_iso {a : S.FundamentalGroupoid} (α : S.BoundaryHolonomy o a)
    {ρ ρ' : S.FundamentalGroupoid ⥤ SingleObj SL(2, k)} (η : ρ ≅ ρ') :
    momentMap α ρ' * (show SL(2, k) from η.hom.app a) =
      (show SL(2, k) from η.hom.app a) * momentMap α ρ :=
  (η.hom.naturality α.1).symm

/-- The trivial representation is not reduced once a corner holonomy exists (`1 ∉ SL₂¹`). -/
theorem const_not_mem_reducedRepresentationVariety {a b : S.FundamentalGroupoid} {γ : a ⟶ b}
    (hγ : S.IsCornerHolonomy o a b γ) :
    (Functor.const S.FundamentalGroupoid).obj (SingleObj.star SL(2, k)) ∉
      reducedRepresentationVariety S o k := by
  intro h
  have h' : (1 : SL(2, k)) 0 0 = 0 := h a b γ hγ
  simp only [Fin.isValue, Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply_eq, one_ne_zero] at h'

/-- With no boundary edge (`A = ∅`) there is no condition: `R̄_SL₂(Σ) = R_SL₂(Σ)`. -/
theorem reducedRepresentationVariety_of_isEmpty [IsEmpty S.Edge] :
    reducedRepresentationVariety S o k = univ :=
  eq_univ_of_forall fun _ a => isEmptyElim (α := S.Edge) a

/-- A representation sending every corner holonomy `α(p)` to `w` is reduced. -/
theorem mem_reducedRepresentationVariety_of_weyl (ρ : S.FundamentalGroupoid ⥤ SingleObj SL(2, k))
    (hρ : ∀ (a b : S.FundamentalGroupoid) (γ : a ⟶ b), S.IsCornerHolonomy o a b γ →
      ρ.map γ = Matrix.SpecialLinearGroup.weylSL k) :
    ρ ∈ reducedRepresentationVariety S o k := fun a b γ hγ =>
  hρ a b γ hγ ▸ (Matrix.SpecialLinearGroup.weylSL_mem_bruhatSmallCell k).1

omit [FiniteDimensional ℝ E] [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F]
  [SecondCountableTopology F] [Fact (Module.finrank ℝ E = 2)] in
/-- `Σ(0, 1)* = D₁` has two boundary circles. -/
theorem IsSigmaZeroStar.card_boundary_zero_one (h : S.IsSigmaZeroStar 0 1) :
    haveI := S.compactSpace
    Nat.card (ConnectedComponents (𝓝.boundary F)) = 2 := by
  obtain ⟨⟨-, h₁, -⟩, -⟩ := h
  exact h₁

end ArcMarkedSurface

namespace ComplementaryLemmas

open BordismPresentation.OneHoledTorus (Body)

/-- The one-holed torus with one edge is the surface `Σ(1, 0)` of the Heisenberg double. -/
theorem exists_heisenbergDouble [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)] :
    ∃ (S : ArcMarkedSurface (𝓡∂ 2) Body)
      (o : ManifoldOrientation ((𝓡∂ 2).prod (𝓡∂ 1)) (Body × Icc (-1 : ℝ) 1))
      (h : IsQuantumModuliSurface S 1 0), Nonempty (Kauffman.HeisenbergDouble S o ℤ 1 h) := by
  obtain ⟨o⟩ := OneHoledTorus.nonempty_orientation
  exact ⟨OneHoledTorus.marked 1, o, ⟨OneHoledTorus.isOfType, Nat.card_fin 1⟩, ⟨1⟩⟩

/-- The one-holed torus has genus one and one boundary circle. -/
theorem OneHoledTorus.hasGenusBoundary : ArcMarkedSurface.HasGenusBoundary (𝓡∂ 2) Body 1 1 := by
  have := isConnected_iff_connectedSpace.1 OneHoledTorus.isConnected_boundary
  let t := ClosedSurfaceSanity.torusHomeomorph
  obtain ⟨e⟩ := OneHoledTorus.nonempty_interior_homeomorph
  obtain ⟨f⟩ := FiniteTypeSurfaceSanity.nonempty_homeomorph_puncturedTorus (t.symm (1, 1))
  refine ⟨inferInstance, Nat.card_unique, {t.symm (1, 1)}, Finset.card_singleton _,
    ⟨e.trans (f.trans (Homeomorph.setCongr ?_)).symm⟩⟩
  rw [Homeomorph.apply_symm_apply]

/-- With two edges the one-holed torus is `Σ(1, 0)*` and no longer `Σ(1, 0)`. -/
theorem exists_isSigmaZeroStar :
    ∃ S : ArcMarkedSurface (𝓡∂ 2) Body,
      S.IsSigmaZeroStar 1 0 ∧ ¬ IsQuantumModuliSurface S 1 0 := by
  have h : Nat.card (OneHoledTorus.marked 2).Edge = 2 := Nat.card_fin 2
  have hb : ∀ a, (OneHoledTorus.marked 2).basepoint a ∈ (𝓡∂ 2).boundary Body := fun a =>
    ArcMarkedSurface.edge_mem _ a _
  refine ⟨OneHoledTorus.marked 2, ⟨OneHoledTorus.hasGenusBoundary, h, fun a b => ?_⟩, fun h' =>
    absurd (h.symm.trans h'.2) (by decide)⟩
  rw [OneHoledTorus.isConnected_boundary.isPreconnected.connectedComponentIn (hb a)]
  exact hb b

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓝 : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {S : ArcMarkedSurface 𝓝 F} {a b : S.FundamentalGroupoid}

/-- A representation of the groupoid of `Σ(g, n)` is given by the values of `2 g + n` loops. -/
theorem IsQuantumModuliSurface.exists_bijective {g n : ℕ} (h : IsQuantumModuliSurface S g n) :
    ∃ γ : (Fin g ⊕ Fin g) ⊕ Fin n → (a ⟶ a), ∀ (G : Type*) [Group G],
      Function.Bijective (β := (Fin g ⊕ Fin g) ⊕ Fin n → G)
        fun (ρ : S.FundamentalGroupoid ⥤ SingleObj G) i => ρ.map (γ i) := by
  obtain ⟨γ, δ, h'⟩ := exists_bijective_map h.1 a
  have : Subsingleton S.FundamentalGroupoid := (Nat.card_eq_one_iff_unique.1 h.2).1
  have : IsEmpty {b // b ≠ a} := ⟨fun b => b.2 (Subsingleton.elim _ _)⟩
  exact ⟨γ, fun G _ => (Equiv.prodUnique _ _).bijective.comp (h' G)⟩

/-- Two matrices belong to the surface of the Heisenberg double: a representation of its groupoid is
given by the values of two loops. -/
theorem IsQuantumModuliSurface.exists_two_loops (h : IsQuantumModuliSurface S 1 0) :
    ∃ α β : a ⟶ a, ∀ (G : Type*) [Group G],
      Function.Bijective (β := G × G)
        fun ρ : S.FundamentalGroupoid ⥤ SingleObj G => (ρ.map α, ρ.map β) := by
  obtain ⟨α, β, δ, h'⟩ := exists_bijective_map_torus h.1 a
  have : Subsingleton S.FundamentalGroupoid := (Nat.card_eq_one_iff_unique.1 h.2).1
  have : IsEmpty {b // b ≠ a} := ⟨fun b => b.2 (Subsingleton.elim _ _)⟩
  exact ⟨α, β, fun G _ => (Equiv.prodUnique _ _).bijective.comp (h' G)⟩

/-- Three matrices belong to the torus with one hole and two edges: a representation is given by the
values of two loops and of one path between the edges. -/
theorem exists_two_loops_and_path (hF : Surface.IsOfType F 1 1 0) (hS : Nat.card S.Edge = 2)
    (hab : b ≠ a) :
    ∃ (α β : a ⟶ a) (γ : a ⟶ b), ∀ (G : Type*) [Group G],
      Function.Bijective (β := (G × G) × G)
        fun ρ : S.FundamentalGroupoid ⥤ SingleObj G => ((ρ.map α, ρ.map β), ρ.map γ) := by
  obtain ⟨α, β, δ, h'⟩ := exists_bijective_map_torus hF a
  let u : Unique {b // b ≠ a} :=
    ⟨⟨⟨b, hab⟩⟩, fun c => Subtype.ext (((Nat.card_eq_two_iff' a).1 hS).unique c.2 hab)⟩
  exact ⟨α, β, δ b, fun G _ =>
    ((Equiv.refl (G × G)).prodCongr (Equiv.funUnique _ G)).bijective.comp (h' G)⟩

end ComplementaryLemmas
