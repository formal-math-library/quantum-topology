import Canon.Skein.QuantumTrace.Basic
import Canon.Skein.Stated.SymplecticLeaf

noncomputable section

open Set unitInterval CategoryTheory MvPolynomial Matrix.SpecialLinearGroup LieAlgebra.SpecialLinear
open scoped MatrixGroups TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "𝔸[" F "]" => Σ x y : _root_.FundamentalGroupoid F, x ⟶ y

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓝 : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  (k : Type*) [Field k]

namespace FundamentalGroupoid

variable {k} in
/-- The gauge action `(g·ρ)(α) = g(t(α)) ρ(α) g(s(α))⁻¹` of `g : Σ → SL₂` on `ρ : Π₁(Σ) → SL₂`.
See more: korinman-stated-skein-survey, §4.4, prose.
Catalogue: qt-con-representation-variety-of-the-fundamental-groupoid. -/
def gaugeAct (g : F → SL(2, k)) (ρ : FundamentalGroupoid F ⥤ SingleObj SL(2, k)) :
    FundamentalGroupoid F ⥤ SingleObj SL(2, k) where
  obj := ρ.obj
  map {x y} α := (g y.as * (show SL(2, k) from ρ.map α) * (g x.as)⁻¹ : SL(2, k))
  map_id x := by
    show g x.as * (show SL(2, k) from ρ.map (𝟙 x)) * (g x.as)⁻¹ = 1
    rw [ρ.map_id, SingleObj.id_as_one, mul_one, mul_inv_cancel]
  map_comp {x y z} α β := by
    show g z.as * (show SL(2, k) from ρ.map (α ≫ β)) * (g x.as)⁻¹ =
      g z.as * (show SL(2, k) from ρ.map β) * (g y.as)⁻¹ *
        (g y.as * (show SL(2, k) from ρ.map α) * (g x.as)⁻¹)
    rw [ρ.map_comp, SingleObj.comp_as_mul]
    simp only [mul_assoc, inv_mul_cancel_left]

variable (F) in
/-- `∆_L(M(α)) = M(t(α)) ⊠ M(α) ⊠ S(M(s(α)))` on `k[X_{α,i,j}] → k[X_{v,i,j}] ⊗ k[X_{α,i,j}]`.
See more: korinman-stated-skein-survey, §4.4, prose.
Catalogue: qt-con-coordinate-rings-of-the-representation-space-and-the-gauge-g. -/
def gaugeCoaction :
    MvPolynomial ((Σ x y : FundamentalGroupoid F, x ⟶ y) × Fin 2 × Fin 2) k →ₐ[k]
      MvPolynomial ((F × Fin 2 × Fin 2) ⊕ ((Σ x y : FundamentalGroupoid F, x ⟶ y) × Fin 2 × Fin 2))
        k :=
  aeval fun x => (((coordMatrix F k x.1.2.1.as).map (rename Sum.inl) *
    (coordMatrix _ k x.1).map (rename Sum.inr) *
    ((coordMatrix F k x.1.1.as).map (rename Sum.inl)).adjugate :
      Matrix (Fin 2) (Fin 2) (MvPolynomial _ k)) x.2.1 x.2.2)

end FundamentalGroupoid

namespace Matrix.SpecialLinearGroup

variable (ι : Type*)

/-- The coproduct `∆(M(v)) = M(v) ⊠ M(v)` of `O[SL₂^ι]`, on `k[X_{v,i,j}]`.
See more: korinman-stated-skein-survey, §4.4, prose.
Catalogue: qt-con-coordinate-rings-of-the-representation-space-and-the-gauge-g. -/
def coordComul : MvPolynomial (ι × Fin 2 × Fin 2) k →ₐ[k]
    MvPolynomial ((ι × Fin 2 × Fin 2) ⊕ (ι × Fin 2 × Fin 2)) k :=
  aeval fun x => (((coordMatrix ι k x.1).map (rename Sum.inl) *
    (coordMatrix ι k x.1).map (rename Sum.inr) : Matrix (Fin 2) (Fin 2) (MvPolynomial _ k))
      x.2.1 x.2.2)

/-- The antipode `S(M(v)) = [[d, -b], [-c, a]]` (the adjugate) of `O[SL₂^ι]`, on `k[X_{v,i,j}]`.
See more: korinman-stated-skein-survey, §4.4, prose.
Catalogue: qt-con-coordinate-rings-of-the-representation-space-and-the-gauge-g. -/
def coordAntipode :
    MvPolynomial (ι × Fin 2 × Fin 2) k →ₐ[k] MvPolynomial (ι × Fin 2 × Fin 2) k :=
  aeval fun x => (coordMatrix ι k x.1).adjugate x.2.1 x.2.2

/-- The counit `ε(M(v)) = 1₂` of `O[SL₂^ι]`, on `k[X_{v,i,j}]`.
See more: korinman-stated-skein-survey, §4.4, prose.
Catalogue: qt-con-coordinate-rings-of-the-representation-space-and-the-gauge-g. -/
def coordCounit : MvPolynomial (ι × Fin 2 × Fin 2) k →ₐ[k] k :=
  aeval fun x => (1 : Matrix (Fin 2) (Fin 2) k) x.2.1 x.2.2

end Matrix.SpecialLinearGroup

namespace ArcMarkedSurface

variable (S : ArcMarkedSurface 𝓝 F)

/-- `R_SL₂(Σ)`: the functors `ρ : Π₁(Σ) → SL₂` sending every path inside `A = ⋃ₐ a` to `1₂`.
See more: korinman-stated-skein-survey, §4.4, prose.
Catalogue: qt-con-representation-variety-of-the-fundamental-groupoid. -/
def relativeRepresentationVariety : Set (_root_.FundamentalGroupoid F ⥤ SingleObj SL(2, k)) :=
  {ρ | ∀ (x y : F) (p : Path x y), (∀ t, p t ∈ ⋃ a, range (S.edge a)) →
    (show SL(2, k) from ρ.map (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk p))) = 1}

/-- The gauge group `G`: the finitely supported `g : Σ → SL₂` with `g = 1₂` on `A`.
See more: korinman-stated-skein-survey, §4.4, prose.
Catalogue: qt-con-representation-variety-of-the-fundamental-groupoid. -/
def gaugeGroup : Subgroup (F → SL(2, k)) where
  carrier := {g | (Function.mulSupport g).Finite ∧ ∀ a t, g (S.edge a t) = 1}
  mul_mem' {g h} hg hh := ⟨(hg.1.union hh.1).subset (Function.mulSupport_mul g h),
    fun a t => by simp only [Pi.mul_apply, hg.2 a t, hh.2 a t, mul_one]⟩
  one_mem' := ⟨by simp only [Function.mulSupport_one, finite_empty], fun _ _ => rfl⟩
  inv_mem' {g} hg := ⟨by rw [Function.mulSupport_inv]; exact hg.1,
    fun a t => by simp only [Pi.inv_apply, hg.2 a t, inv_one]⟩

/-- `O[R_SL₂(Σ)] = k[X_{α,i,j}] / (det M(α) − 1, M(β ≫ α) − M(α)M(β), M(α₀) − 1₂ for α₀ ⊂ A)`.
See more: korinman-stated-skein-survey, §4.4, prose.
Catalogue: qt-con-coordinate-rings-of-the-representation-space-and-the-gauge-g. -/
def representationIdeal :
    Ideal (MvPolynomial ((Σ x y : _root_.FundamentalGroupoid F, x ⟶ y) × Fin 2 × Fin 2) k) :=
  detIdeal _ k ⊔ Ideal.span {r | (∃ (x y z : _root_.FundamentalGroupoid F) (f : x ⟶ y) (h : y ⟶ z)
      (i j : Fin 2), r = (coordMatrix 𝔸[F] k ⟨x, z, f ≫ h⟩ -
        coordMatrix 𝔸[F] k ⟨y, z, h⟩ * coordMatrix 𝔸[F] k ⟨x, y, f⟩) i j) ∨
    ∃ (x y : F) (p : Path x y) (i j : Fin 2), (∀ t, p t ∈ ⋃ a, range (S.edge a)) ∧
      r = (coordMatrix 𝔸[F] k ⟨⟨x⟩, ⟨y⟩,
        FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk p)⟩ - 1) i j}

/-- `O[G] = k[X_{v,i,j}] / (det M(v) − 1, M(v₀) − 1₂ for v₀ ∈ A)`.
See more: korinman-stated-skein-survey, §4.4, prose.
Catalogue: qt-con-coordinate-rings-of-the-representation-space-and-the-gauge-g. -/
def gaugeIdeal : Ideal (MvPolynomial (F × Fin 2 × Fin 2) k) :=
  detIdeal F k ⊔
    Ideal.span {r | ∃ (a : S.Edge) (t : I) (i j : Fin 2),
      r = (coordMatrix F k (S.edge a t) - 1) i j}

/-- `O[R_SL₂(Σ)] = k[X_{α,i,j}] / representationIdeal`.
See more: korinman-stated-skein-survey, §4.4, prose.
Catalogue: qt-con-coordinate-rings-of-the-representation-space-and-the-gauge-g. -/
abbrev RepresentationCoordinateRing : Type _ :=
  MvPolynomial (𝔸[F] × Fin 2 × Fin 2) k ⧸ S.representationIdeal k

/-- `O[G] = k[X_{v,i,j}] / gaugeIdeal`.
See more: korinman-stated-skein-survey, §4.4, prose.
Catalogue: qt-con-coordinate-rings-of-the-representation-space-and-the-gauge-g. -/
abbrev GaugeCoordinateRing : Type _ := MvPolynomial (F × Fin 2 × Fin 2) k ⧸ S.gaugeIdeal k

section DefinitionObligations

variable {k S}

/-- Obligation of `gaugeComul`, `gaugeCounit` and `gaugeAntipode`: an algebra map out of
`k[X_{v,i,j}]` kills `gaugeIdeal` when it sends every `M(v)` to a matrix of determinant `1` and
every `M(v₀)`, `v₀ ∈ A`, to `1₂`.
See more: korinman-stated-skein-survey, §4.4, prose.
Catalogue: qt-con-coordinate-rings-of-the-representation-space-and-the-gauge-g. -/
theorem map_eq_zero_of_mem_gaugeIdeal {T : Type*} [CommRing T] [Algebra k T]
    (φ : MvPolynomial (F × Fin 2 × Fin 2) k →ₐ[k] T)
    (hdet : ∀ v, ((coordMatrix F k v).map φ).det = 1)
    (hA : ∀ a t, (coordMatrix F k (S.edge a t)).map φ = 1) :
    ∀ r ∈ S.gaugeIdeal k, φ r = 0 := by
  suffices h : S.gaugeIdeal k ≤ RingHom.ker φ from fun r hr => h hr
  refine sup_le ?_ ?_
  · rw [detIdeal, Ideal.span_le]
    rintro _ ⟨v, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_one, AlgHom.map_det, AlgHom.mapMatrix_apply,
      hdet, sub_self]
  · rw [Ideal.span_le]
    rintro _ ⟨a, t, i, j, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, ← Matrix.map_apply (f := φ), ← AlgHom.mapMatrix_apply,
      map_sub, map_one, AlgHom.mapMatrix_apply, hA a t, sub_self, Matrix.zero_apply]

/-- Obligation of `representationCoaction`: an algebra map out of `k[X_{α,i,j}]` kills
`representationIdeal` when it sends every `M(α)` to a matrix of determinant `1`, is
multiplicative on `M(f ≫ h) = M(h) M(f)` and sends `M(α₀)`, `α₀ ⊂ A`, to `1₂`.
See more: korinman-stated-skein-survey, §4.4, prose.
Catalogue: qt-con-coordinate-rings-of-the-representation-space-and-the-gauge-g. -/
theorem map_eq_zero_of_mem_representationIdeal {T : Type*} [CommRing T] [Algebra k T]
    (φ : MvPolynomial (𝔸[F] × Fin 2 × Fin 2) k →ₐ[k] T)
    (hdet : ∀ α, ((coordMatrix 𝔸[F] k α).map φ).det = 1)
    (hcomp : ∀ (x y z : _root_.FundamentalGroupoid F) (f : x ⟶ y) (h : y ⟶ z),
      (coordMatrix 𝔸[F] k ⟨x, z, f ≫ h⟩).map φ =
        (coordMatrix 𝔸[F] k ⟨y, z, h⟩).map φ * (coordMatrix 𝔸[F] k ⟨x, y, f⟩).map φ)
    (hA : ∀ (x y : F) (p : Path x y), (∀ t, p t ∈ ⋃ a, range (S.edge a)) →
      (coordMatrix 𝔸[F] k ⟨⟨x⟩, ⟨y⟩,
        FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk p)⟩).map φ = 1) :
    ∀ r ∈ S.representationIdeal k, φ r = 0 := by
  suffices h : S.representationIdeal k ≤ RingHom.ker φ from fun r hr => h hr
  refine sup_le ?_ ?_
  · rw [detIdeal, Ideal.span_le]
    rintro _ ⟨v, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_one, AlgHom.map_det, AlgHom.mapMatrix_apply,
      hdet, sub_self]
  · rw [Ideal.span_le]
    rintro _ (⟨x, y, z, f, h, i, j, rfl⟩ | ⟨x, y, p, i, j, hp, rfl⟩)
    · rw [SetLike.mem_coe, RingHom.mem_ker, ← Matrix.map_apply (f := φ), ← AlgHom.mapMatrix_apply,
        map_sub, map_mul, AlgHom.mapMatrix_apply, AlgHom.mapMatrix_apply, AlgHom.mapMatrix_apply,
        hcomp, sub_self, Matrix.zero_apply]
    · rw [SetLike.mem_coe, RingHom.mem_ker, ← Matrix.map_apply (f := φ), ← AlgHom.mapMatrix_apply,
        map_sub, map_one, AlgHom.mapMatrix_apply, hA x y p hp, sub_self, Matrix.zero_apply]

/-- Obligation of `gaugeComul`, `gaugeAntipode` and `representationCoaction`: `det M(v) = 1` in
`O[G]`, after any algebra map.
See more: korinman-stated-skein-survey, §4.4, prose.
Catalogue: qt-con-coordinate-rings-of-the-representation-space-and-the-gauge-g. -/
theorem det_map_gaugeCoordinateRing {T : Type*} [CommRing T] [Algebra k T]
    (ψ : S.GaugeCoordinateRing k →ₐ[k] T) (v : F) :
    ((coordMatrix F k v).map (ψ.comp (Ideal.Quotient.mkₐ k (S.gaugeIdeal k)))).det = 1 := by
  have h : Ideal.Quotient.mk (S.gaugeIdeal k) (coordMatrix F k v).det = 1 := by
    rw [← map_one (Ideal.Quotient.mk (S.gaugeIdeal k))]
    exact Ideal.Quotient.eq.2 (Ideal.mem_sup_left (Ideal.subset_span ⟨v, rfl⟩))
  rw [← AlgHom.mapMatrix_apply, ← AlgHom.map_det, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, h,
    map_one]

/-- Obligation of `gaugeComul`, `gaugeAntipode` and `representationCoaction`: `M(v₀) = 1₂` in
`O[G]` for `v₀ ∈ A`, after any algebra map.
See more: korinman-stated-skein-survey, §4.4, prose.
Catalogue: qt-con-coordinate-rings-of-the-representation-space-and-the-gauge-g. -/
private theorem map_gaugeCoordinateRing_edge {T : Type*} [CommRing T] [Algebra k T]
    (ψ : S.GaugeCoordinateRing k →ₐ[k] T) (a : S.Edge) (t : I) :
    (coordMatrix F k (S.edge a t)).map (ψ.comp (Ideal.Quotient.mkₐ k (S.gaugeIdeal k))) = 1 := by
  ext i j
  have h : Ideal.Quotient.mk (S.gaugeIdeal k) ((coordMatrix F k (S.edge a t)) i j) =
      Ideal.Quotient.mk (S.gaugeIdeal k) ((1 : Matrix (Fin 2) (Fin 2) _) i j) :=
    Ideal.Quotient.eq.2 (Ideal.mem_sup_right (Ideal.subset_span ⟨a, t, i, j, by
      rw [Matrix.sub_apply]⟩))
  rw [Matrix.map_apply, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, h, Matrix.one_apply,
    Matrix.one_apply]
  split_ifs <;> simp only [map_one, map_zero]

/-- Obligation of `representationCoaction`: `det M(α) = 1` in `O[R_SL₂(Σ)]`, after any algebra
map.
See more: korinman-stated-skein-survey, §4.4, prose.
Catalogue: qt-con-coordinate-rings-of-the-representation-space-and-the-gauge-g. -/
theorem det_map_representationCoordinateRing {T : Type*} [CommRing T] [Algebra k T]
    (ψ : S.RepresentationCoordinateRing k →ₐ[k] T) (α : 𝔸[F]) :
    ((coordMatrix 𝔸[F] k α).map
      (ψ.comp (Ideal.Quotient.mkₐ k (S.representationIdeal k)))).det = 1 := by
  have h : Ideal.Quotient.mk (S.representationIdeal k) (coordMatrix 𝔸[F] k α).det = 1 := by
    rw [← map_one (Ideal.Quotient.mk (S.representationIdeal k))]
    exact Ideal.Quotient.eq.2 (Ideal.mem_sup_left (Ideal.subset_span ⟨α, rfl⟩))
  rw [← AlgHom.mapMatrix_apply, ← AlgHom.map_det, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, h,
    map_one]

/-- Obligation of `representationCoaction`: `M(f ≫ h) = M(h) M(f)` in `O[R_SL₂(Σ)]`, after any
algebra map.
See more: korinman-stated-skein-survey, §4.4, prose.
Catalogue: qt-con-coordinate-rings-of-the-representation-space-and-the-gauge-g. -/
theorem map_representationCoordinateRing_comp {T : Type*} [CommRing T] [Algebra k T]
    (ψ : S.RepresentationCoordinateRing k →ₐ[k] T) {x y z : _root_.FundamentalGroupoid F}
    (f : x ⟶ y) (h : y ⟶ z) :
    (coordMatrix 𝔸[F] k ⟨x, z, f ≫ h⟩).map
        (ψ.comp (Ideal.Quotient.mkₐ k (S.representationIdeal k))) =
      (coordMatrix 𝔸[F] k ⟨y, z, h⟩).map
          (ψ.comp (Ideal.Quotient.mkₐ k (S.representationIdeal k))) *
        (coordMatrix 𝔸[F] k ⟨x, y, f⟩).map
          (ψ.comp (Ideal.Quotient.mkₐ k (S.representationIdeal k))) := by
  set q := Ideal.Quotient.mkₐ k (S.representationIdeal k)
  have hq : q.mapMatrix (coordMatrix 𝔸[F] k ⟨x, z, f ≫ h⟩) =
      q.mapMatrix (coordMatrix 𝔸[F] k ⟨y, z, h⟩ * coordMatrix 𝔸[F] k ⟨x, y, f⟩) := by
    ext i j
    exact Ideal.Quotient.eq.2 (Ideal.mem_sup_right (Ideal.subset_span
      (Or.inl ⟨x, y, z, f, h, i, j, by rw [Matrix.sub_apply]⟩)))
  change ψ.mapMatrix (q.mapMatrix _) = ψ.mapMatrix (q.mapMatrix _) * ψ.mapMatrix (q.mapMatrix _)
  rw [hq, map_mul, map_mul]

/-- Obligation of `representationCoaction`: `M(α₀) = 1₂` in `O[R_SL₂(Σ)]` for `α₀ ⊂ A`, after
any algebra map.
See more: korinman-stated-skein-survey, §4.4, prose.
Catalogue: qt-con-coordinate-rings-of-the-representation-space-and-the-gauge-g. -/
theorem map_representationCoordinateRing_path {T : Type*} [CommRing T] [Algebra k T]
    (ψ : S.RepresentationCoordinateRing k →ₐ[k] T) {x y : F} (p : Path x y)
    (hp : ∀ t, p t ∈ ⋃ a, range (S.edge a)) :
    (coordMatrix 𝔸[F] k ⟨⟨x⟩, ⟨y⟩,
      FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk p)⟩).map
        (ψ.comp (Ideal.Quotient.mkₐ k (S.representationIdeal k))) = 1 := by
  set q := Ideal.Quotient.mkₐ k (S.representationIdeal k)
  have hq : q.mapMatrix (coordMatrix 𝔸[F] k ⟨⟨x⟩, ⟨y⟩, FundamentalGroupoid.fromPath
      (Path.Homotopic.Quotient.mk p)⟩) = q.mapMatrix (1 : Matrix (Fin 2) (Fin 2) _) := by
    ext i j
    exact Ideal.Quotient.eq.2 (Ideal.mem_sup_right (Ideal.subset_span
      (Or.inr ⟨x, y, p, i, j, hp, by rw [Matrix.sub_apply]⟩)))
  change ψ.mapMatrix (q.mapMatrix _) = 1
  rw [hq, map_one, map_one]

/-- Obligation of `gaugeComul`: `M(v) ↦ L(M(v)) R(M(v))` kills `gaugeIdeal`, for algebra maps
`L, R` out of `O[G]`: `∆` descends.
See more: korinman-stated-skein-survey, §4.4, prose.
Catalogue: qt-con-coordinate-rings-of-the-representation-space-and-the-gauge-g. -/
private theorem coordComul_map_eq_zero {T : Type*} [CommRing T] [Algebra k T]
    (L R : S.GaugeCoordinateRing k →ₐ[k] T) : ∀ r ∈ S.gaugeIdeal k,
      (aeval (Sum.elim (fun v => L (Ideal.Quotient.mk _ (X v)))
        fun v => R (Ideal.Quotient.mk _ (X v)))).comp (coordComul k F) r = 0 := by
  have key : ∀ v, (coordMatrix F k v).map ((aeval (Sum.elim
      (fun v => L (Ideal.Quotient.mk _ (X v))) fun v => R (Ideal.Quotient.mk _ (X v)))).comp
        (coordComul k F)) = (coordMatrix F k v).map (L.comp (Ideal.Quotient.mkₐ k _)) *
      (coordMatrix F k v).map (R.comp (Ideal.Quotient.mkₐ k _)) := fun v => by
    ext i j
    simp only [coordMatrix, coordComul, Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply,
      rename_X, Fin.sum_univ_two, Fin.isValue, aeval_eq_bind₁, AlgHom.coe_comp,
      Function.comp_apply, bind₁_X_right, map_add, map_mul, aeval_X, Sum.elim_inl, Sum.elim_inr,
      Ideal.Quotient.mkₐ_eq_mk]
  exact map_eq_zero_of_mem_gaugeIdeal _
    (fun v => by rw [key, Matrix.det_mul, det_map_gaugeCoordinateRing,
      det_map_gaugeCoordinateRing, mul_one])
    (fun a t => by rw [key, map_gaugeCoordinateRing_edge, map_gaugeCoordinateRing_edge, mul_one])

/-- Obligation of `representationCoaction` and `GroupoidGenerators.comparisonMap`: `∆_L` takes
`M(α)` to `L(M(t(α))) R(M(α)) L(S(M(s(α))))`, for algebra maps `L` out of `O[G]` and `R` out of
`O[R_SL₂(Σ)]`.
See more: korinman-stated-skein-survey, §4.4, prose.
Catalogue: qt-con-coordinate-rings-of-the-representation-space-and-the-gauge-g. -/
theorem map_gaugeCoaction {T : Type*} [CommRing T] [Algebra k T]
    (L : S.GaugeCoordinateRing k →ₐ[k] T) (R : S.RepresentationCoordinateRing k →ₐ[k] T)
    (α : 𝔸[F]) : (coordMatrix 𝔸[F] k α).map ((aeval (Sum.elim
      (fun v => L (Ideal.Quotient.mk _ (X v))) fun α => R (Ideal.Quotient.mk _ (X α)))).comp
        (FundamentalGroupoid.gaugeCoaction F k)) =
      (coordMatrix F k α.2.1.as).map (L.comp (Ideal.Quotient.mkₐ k (S.gaugeIdeal k))) *
        (coordMatrix 𝔸[F] k α).map (R.comp (Ideal.Quotient.mkₐ k (S.representationIdeal k))) *
        ((coordMatrix F k α.1.as).map
          (L.comp (Ideal.Quotient.mkₐ k (S.gaugeIdeal k)))).adjugate := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [coordMatrix, FundamentalGroupoid.gaugeCoaction, Matrix.adjugate_fin_two,
      Fin.isValue, Matrix.map_apply, Matrix.of_apply, rename_X, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, aeval_eq_bind₁, AlgHom.coe_comp, Fin.zero_eta, Fin.mk_one,
      Function.comp_apply, bind₁_X_right, mul_neg, map_add, map_mul, aeval_X, Sum.elim_inl,
      Sum.elim_inr, map_neg, Ideal.Quotient.mkₐ_eq_mk]

/-- Obligation of `representationCoaction`: `M(α) ↦ L(M(t(α))) R(M(α)) L(S(M(s(α))))` kills
`representationIdeal`, for algebra maps `L` out of `O[G]` and `R` out of `O[R_SL₂(Σ)]`: `∆_L`
descends.
See more: korinman-stated-skein-survey, §4.4, prose.
Catalogue: qt-con-coordinate-rings-of-the-representation-space-and-the-gauge-g. -/
private theorem gaugeCoaction_map_eq_zero {T : Type*} [CommRing T] [Algebra k T]
    (L : S.GaugeCoordinateRing k →ₐ[k] T) (R : S.RepresentationCoordinateRing k →ₐ[k] T) :
    ∀ r ∈ S.representationIdeal k,
      (aeval (Sum.elim (fun v => L (Ideal.Quotient.mk _ (X v)))
        fun α => R (Ideal.Quotient.mk _ (X α)))).comp (FundamentalGroupoid.gaugeCoaction F k) r =
        0 := by
  set L' := L.comp (Ideal.Quotient.mkₐ k (S.gaugeIdeal k))
  set R' := R.comp (Ideal.Quotient.mkₐ k (S.representationIdeal k))
  have key : ∀ α : 𝔸[F], (coordMatrix 𝔸[F] k α).map ((aeval (Sum.elim
      (fun v => L (Ideal.Quotient.mk _ (X v))) fun α => R (Ideal.Quotient.mk _ (X α)))).comp
        (FundamentalGroupoid.gaugeCoaction F k)) = (coordMatrix F k α.2.1.as).map L' *
      (coordMatrix 𝔸[F] k α).map R' * ((coordMatrix F k α.1.as).map L').adjugate :=
    map_gaugeCoaction L R
  have hadj : ∀ v, ((coordMatrix F k v).map L').adjugate * (coordMatrix F k v).map L' = 1 :=
    fun v => by rw [Matrix.adjugate_mul, det_map_gaugeCoordinateRing, one_smul]
  have hL : ∀ x ∈ ⋃ a, range (S.edge a), (coordMatrix F k x).map L' = 1 := fun x hx => by
    obtain ⟨a, t, rfl⟩ : ∃ a t, S.edge a t = x := by
      simpa only [Subtype.exists, mem_Icc, mem_iUnion, mem_range] using hx
    exact map_gaugeCoordinateRing_edge _ a t
  refine map_eq_zero_of_mem_representationIdeal _ (fun α => ?_) (fun x y z f h => ?_)
    (fun x y p hp => ?_)
  · rw [key, Matrix.det_mul, Matrix.det_mul, Matrix.det_adjugate, det_map_gaugeCoordinateRing,
      det_map_gaugeCoordinateRing, det_map_representationCoordinateRing, one_pow, mul_one, mul_one]
  · rw [key, key, key, map_representationCoordinateRing_comp]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc _ ((coordMatrix F k y.as).map L'), hadj, Matrix.one_mul]
  · rw [key, map_representationCoordinateRing_path _ p hp,
      hL y (by simpa only [mem_iUnion, mem_range, Subtype.exists, mem_Icc, Path.target] using hp 1),
      hL x (by simpa only [mem_iUnion, mem_range, Subtype.exists, mem_Icc, Path.source] using hp 0),
      Matrix.adjugate_one, Matrix.one_mul, Matrix.one_mul]

end DefinitionObligations

/-- The coproduct `∆ : O[G] → O[G] ⊗ O[G]`, `∆(M(v)) = M(v) ⊠ M(v)`, descended from
`coordComul`.
See more: korinman-stated-skein-survey, §4.4, prose.
Catalogue: qt-con-coordinate-rings-of-the-representation-space-and-the-gauge-g. -/
def gaugeComul :
    S.GaugeCoordinateRing k →ₐ[k] S.GaugeCoordinateRing k ⊗[k] S.GaugeCoordinateRing k :=
  Ideal.Quotient.liftₐ _ _ <| coordComul_map_eq_zero (k := k) (S := S)
    (T := S.GaugeCoordinateRing k ⊗[k] S.GaugeCoordinateRing k)
    Algebra.TensorProduct.includeLeft Algebra.TensorProduct.includeRight

/-- The counit `ε : O[G] → k`, `ε(M(v)) = 1₂`, descended from `coordCounit`.
See more: korinman-stated-skein-survey, §4.4, prose.
Catalogue: qt-con-coordinate-rings-of-the-representation-space-and-the-gauge-g. -/
def gaugeCounit : S.GaugeCoordinateRing k →ₐ[k] k :=
  have key : ∀ v, (coordMatrix F k v).map (coordCounit k F) = 1 := fun v => by
    ext i j
    simp only [coordMatrix, coordCounit, aeval_eq_eval, Matrix.map_apply, Matrix.of_apply,
      eval_X]
  Ideal.Quotient.liftₐ _ (coordCounit k F) <| map_eq_zero_of_mem_gaugeIdeal _
    (fun v => by rw [key, Matrix.det_one]) (fun a t => key _)

/-- The antipode `S : O[G] → O[G]`, `S(M(v)) = M(v)⁻¹` (the adjugate), descended from
`coordAntipode`.
See more: korinman-stated-skein-survey, §4.4, prose.
Catalogue: qt-con-coordinate-rings-of-the-representation-space-and-the-gauge-g. -/
def gaugeAntipode : S.GaugeCoordinateRing k →ₐ[k] S.GaugeCoordinateRing k :=
  let q := Ideal.Quotient.mkₐ k (S.gaugeIdeal k)
  have key : ∀ v, (coordMatrix F k v).map (q.comp (coordAntipode k F)) =
      (q.mapMatrix (coordMatrix F k v)).adjugate := fun v => by
    rw [← AlgHom.map_adjugate]
    ext i j
    simp only [coordMatrix, coordAntipode, aeval_eq_bind₁, AlgHom.coe_comp,
      Ideal.Quotient.mkₐ_eq_mk, Matrix.map_apply, Matrix.of_apply, Function.comp_apply,
      bind₁_X_right, AlgHom.mapMatrix_apply, q]
  have hq : ∀ v, (q.mapMatrix (coordMatrix F k v)).det = 1 :=
    det_map_gaugeCoordinateRing (AlgHom.id k _)
  have hq' : ∀ a t, q.mapMatrix (coordMatrix F k (S.edge a t)) = 1 :=
    map_gaugeCoordinateRing_edge (AlgHom.id k _)
  Ideal.Quotient.liftₐ _ (q.comp (coordAntipode k F)) <|
    map_eq_zero_of_mem_gaugeIdeal _ (fun v => by rw [key, Matrix.det_adjugate, hq, one_pow])
    (fun a t => by rw [key, hq', Matrix.adjugate_one])

/-- The comodule map `∆_L : O[R_SL₂(Σ)] → O[G] ⊗ O[R_SL₂(Σ)]`,
`∆_L(M(α)) = M(t(α)) ⊠ M(α) ⊠ S(M(s(α)))`, descended from `gaugeCoaction`.
See more: korinman-stated-skein-survey, §4.4, prose.
Catalogue: qt-con-coordinate-rings-of-the-representation-space-and-the-gauge-g. -/
def representationCoaction : S.RepresentationCoordinateRing k →ₐ[k]
    S.GaugeCoordinateRing k ⊗[k] S.RepresentationCoordinateRing k :=
  Ideal.Quotient.liftₐ _ _ <| gaugeCoaction_map_eq_zero (k := k) (S := S)
    (T := S.GaugeCoordinateRing k ⊗[k] S.RepresentationCoordinateRing k)
    Algebra.TensorProduct.includeLeft Algebra.TensorProduct.includeRight

/-- The discrete representation space `R_SL₂(Σ, P) = {ρ ∈ SL₂^G | R_j(ρ) = 1₂}`, `P = (G, RL)`.
See more: korinman-stated-skein-survey, §4.4, prose ('Discrete models').
Catalogue: qt-con-discrete-representation-space-from-a-finite-presentation. -/
def GroupoidGenerators.representationSpace (G : S.GroupoidGenerators) {κ : Type}
    (base : κ → G.Vertex)
    (word : ∀ j, @Quiver.Path (Quiver.Symmetrify G.Vertex) _ (base j) (base j)) :
    Set (G.ι → SL(2, k)) :=
  {ρ | ∀ j, (show SL(2, k) from (Quiver.FreeGroupoid.lift (V' := SingleObj SL(2, k))
    { obj := fun _ => SingleObj.star _
      map := fun {a b : G.Vertex} (e : a ⟶ b) => (ρ e.1 : SL(2, k)) }).map
      (G.wordHom (word j))) = 1}

variable {S k} in
/-- `Res : R_SL₂(Σ) → R_SL₂(Σ, P)`, `ρ ↦ (ρ(β_i))_i`, inducing `Ψ_P : X_SL₂(Σ) → X_SL₂(Σ, P)`.
See more: korinman-stated-skein-survey, §4.4, prose ('Discrete models').
Catalogue: qt-con-discrete-gauge-group-discrete-character-variety-and-comparis. -/
def GroupoidGenerators.restrict (G : S.GroupoidGenerators)
    (ρ : _root_.FundamentalGroupoid F ⥤ SingleObj SL(2, k)) (i : G.ι) : SL(2, k) :=
  ρ.map (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (G.path i)))

variable {S} in
/-- `G_V = {g : V → SL₂ | g(v_a) = 1₂} ≅ SL₂^{V̊}`, `mark a = v_a`.
See more: korinman-stated-skein-survey, §4.4, prose ('Discrete models').
Catalogue: qt-con-discrete-gauge-group-discrete-character-variety-and-comparis. -/
def discreteGaugeGroup {V : Type*} (mark : S.Edge → V) : Subgroup (V → SL(2, k)) where
  carrier := {g | ∀ a, g (mark a) = 1}
  mul_mem' hg hh a := by simp only [Pi.mul_apply, hg a, hh a, mul_one]
  one_mem' _ := rfl
  inv_mem' hg a := by simp only [Pi.inv_apply, hg a, inv_one]

variable {k} in
/-- `(g·ρ)(β) = g(t(β)) ρ(β) g(s(β))⁻¹` of `G_V` on `SL₂^G`.
See more: korinman-stated-skein-survey, §4.4, prose ('Discrete models').
Catalogue: qt-con-discrete-gauge-group-discrete-character-variety-and-comparis. -/
def discreteGaugeAct {V ι : Type*} (src tgt : ι → V) (g : V → SL(2, k)) (ρ : ι → SL(2, k)) :
    ι → SL(2, k) := fun i => g (tgt i) * ρ i * (g (src i))⁻¹

/-- `O[X_SL₂(Σ)]`, the algebra of functions on the *relative character variety* of a marked surface:
the regular functions `f` on `R_SL₂(Σ)` that are coinvariant for the gauge group, `∆_L(f) = 1 ⊗ f`.

See more: korinman-stated-skein-survey p.32
Convention: `k` is any field; the source takes the complex numbers. -/
def _root_.ComplementaryLemmas.characterCoordinateRing :
    Subalgebra k (S.RepresentationCoordinateRing k) :=
  AlgHom.equalizer (S.representationCoaction k) Algebra.TensorProduct.includeRight

/-- The *relative character variety* `X_SL₂(Σ) = R_SL₂(Σ) // G` of a marked surface as a set of
points: the algebra maps `O[X_SL₂(Σ)] → k`.

See more: korinman-stated-skein-survey p.32
Convention: `k` is any field, and the variety is given by its points with values in `k`; the source takes the complex numbers. -/
abbrev GaugeQuotient : Type _ := ComplementaryLemmas.characterCoordinateRing k S →ₐ[k] k

variable {S k} in
/-- The functions `X_{α,i,j}` are coinvariant when `α` begins and ends on `A`.
See more: korinman-stated-skein-survey, §4.4, prose.
Catalogue: qt-con-discrete-gauge-group-discrete-character-variety-and-comparis. -/
theorem _root_.ComplementaryLemmas.mk_X_mem_characterCoordinateRing {a b : S.Edge} {s t : I}
    (α : (⟨S.edge a s⟩ : _root_.FundamentalGroupoid F) ⟶ ⟨S.edge b t⟩) (i j : Fin 2) :
    Ideal.Quotient.mk _ (X (⟨_, _, α⟩, i, j)) ∈ ComplementaryLemmas.characterCoordinateRing k S := by
  have hL := map_gaugeCoordinateRing_edge (k := k) (S := S)
    (T := S.GaugeCoordinateRing k ⊗[k] S.RepresentationCoordinateRing k)
    Algebra.TensorProduct.includeLeft
  have h := map_gaugeCoaction (k := k) (S := S)
    (T := S.GaugeCoordinateRing k ⊗[k] S.RepresentationCoordinateRing k)
    Algebra.TensorProduct.includeLeft Algebra.TensorProduct.includeRight ⟨_, _, α⟩
  dsimp only at h
  rw [hL a s, hL b t, Matrix.adjugate_one, Matrix.one_mul, Matrix.mul_one] at h
  exact congrFun (congrFun h i) j

variable {k} in
/-- The left `SL₂`-action dual to `∆^L_a` (bigon glued at `a`): the gauge transformation `g` on `a`.
See more: korinman-stated-skein-survey, §4.4, prose.
Catalogue: qt-con-poisson-comodule-maps-on-relative-character-varieties-from-g. -/
def arcLeftAction (a : S.Edge) (g : SL(2, k))
    (ρ : _root_.FundamentalGroupoid F ⥤ SingleObj SL(2, k)) :
    _root_.FundamentalGroupoid F ⥤ SingleObj SL(2, k) :=
  FundamentalGroupoid.gaugeAct ((range (S.edge a)).mulIndicator fun _ => g) ρ

variable {k} in
/-- The right `SL₂`-action dual to `∆^R_a`: `ρ ◁ g`, the gauge transformation `g⁻¹` on `a`.
See more: korinman-stated-skein-survey, §4.4, prose.
Catalogue: qt-con-poisson-comodule-maps-on-relative-character-varieties-from-g. -/
def arcRightAction (a : S.Edge) (g : SL(2, k))
    (ρ : _root_.FundamentalGroupoid F ⥤ SingleObj SL(2, k)) :
    _root_.FundamentalGroupoid F ⥤ SingleObj SL(2, k) :=
  FundamentalGroupoid.gaugeAct ((range (S.edge a)).mulIndicator fun _ => g⁻¹) ρ

open Classical in
/-- `∆^L_a` on `k[X_{α,i,j}] → O[SL₂] ⊗ k[X_{α,i,j}]` (as `k[σ_{SL₂} ⊕ σ_R]`), dual to
`arcLeftAction`: `M(α) ↦ N^{[t(α) ∈ a]} M(α) S(N)^{[s(α) ∈ a]}`, `N` the matrix of `O[SL₂]`.
See more: korinman-stated-skein-survey, §4.4, prose.
Catalogue: qt-con-poisson-comodule-maps-on-relative-character-varieties-from-g. -/
def arcLeftCoaction (a : S.Edge) : MvPolynomial (𝔸[F] × Fin 2 × Fin 2) k →ₐ[k]
    MvPolynomial ((Unit × Fin 2 × Fin 2) ⊕ (𝔸[F] × Fin 2 × Fin 2)) k :=
  aeval fun x => (((if x.1.2.1.as ∈ range (S.edge a) then
      (coordMatrix Unit k ()).map (rename Sum.inl) else 1) *
    (coordMatrix 𝔸[F] k x.1).map (rename Sum.inr) *
    (if x.1.1.as ∈ range (S.edge a) then
      (coordMatrix Unit k ()).map (rename Sum.inl) else 1).adjugate :
        Matrix (Fin 2) (Fin 2) (MvPolynomial _ k)) x.2.1 x.2.2)

open Classical in
/-- `∆^R_a` on `k[X_{α,i,j}] → k[X_{α,i,j}] ⊗ O[SL₂]` (as `k[σ_R ⊕ σ_{SL₂}]`), dual to
`arcRightAction`: `M(α) ↦ S(N)^{[t(α) ∈ a]} M(α) N^{[s(α) ∈ a]}`, `N` the matrix of `O[SL₂]`.
See more: korinman-stated-skein-survey, §4.4, prose.
Catalogue: qt-con-poisson-comodule-maps-on-relative-character-varieties-from-g. -/
def arcRightCoaction (a : S.Edge) : MvPolynomial (𝔸[F] × Fin 2 × Fin 2) k →ₐ[k]
    MvPolynomial ((𝔸[F] × Fin 2 × Fin 2) ⊕ (Unit × Fin 2 × Fin 2)) k :=
  aeval fun x => (((if x.1.2.1.as ∈ range (S.edge a) then
      ((coordMatrix Unit k ()).map (rename Sum.inr)).adjugate else 1) *
    (coordMatrix 𝔸[F] k x.1).map (rename Sum.inl) *
    (if x.1.1.as ∈ range (S.edge a) then (coordMatrix Unit k ()).map (rename Sum.inr) else 1) :
      Matrix (Fin 2) (Fin 2) (MvPolynomial _ k)) x.2.1 x.2.2)

section ArcCoactionObligations

variable {k S}

/-- Obligation of `representationArcLeftCoaction` and `representationArcRightCoaction`: a path
inside `A = ⋃ₐ a` stays in one edge (the edges are disjoint closed arcs).
See more: korinman-stated-skein-survey, §4.4, prose.
Catalogue: qt-con-poisson-comodule-maps-on-relative-character-varieties-from-g. -/
private theorem path_subset_edge {x y : F} (p : Path x y)
    (hp : ∀ t, p t ∈ ⋃ a, range (S.edge a)) : ∃ a, ∀ t, p t ∈ range (S.edge a) := by
  have := S.t2Space
  have hcl : ∀ a, IsClosed (range (S.edge a)) := fun a =>
    (isCompact_range (S.edge a).continuous).isClosed
  obtain ⟨a, ha⟩ : ∃ a, p 0 ∈ range (S.edge a) := by simpa only [mem_iUnion] using hp 0
  have hdisj : Disjoint (range (S.edge a)) (⋃ b ∈ ({a}ᶜ : Set S.Edge), range (S.edge b)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨t, rfl⟩ h
    simp only [mem_iUnion, mem_range, mem_compl_iff, mem_singleton_iff] at h
    obtain ⟨b, hb, u, hu⟩ := h
    exact hb (congrArg Prod.fst (S.injective (a₁ := (b, u)) (a₂ := (a, t)) hu))
  have hcov : range p ⊆ range (S.edge a) ∪ ⋃ b ∈ ({a}ᶜ : Set S.Edge), range (S.edge b) := by
    rintro _ ⟨t, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b, p t ∈ range (S.edge b) := by simpa only [mem_iUnion] using hp t
    by_cases h : b = a
    · exact Or.inl (h ▸ hb)
    · exact Or.inr (mem_biUnion (by simpa only [mem_compl_iff, mem_singleton_iff] using h) hb)
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 (isPreconnected_range p.continuous) _ _
    (hcl a) ((Set.toFinite _).isClosed_biUnion fun b _ => hcl b) hcov
    (by rw [hdisj.inter_eq, inter_empty]) with hsub | hsub
  · exact ⟨a, fun t => hsub ⟨t, rfl⟩⟩
  · exact absurd (hsub ⟨0, rfl⟩) (Set.disjoint_left.1 hdisj ha)

/-- Obligation of `representationArcLeftCoaction` and `representationArcRightCoaction`: the two
ends of a path inside `A` lie on the same edge.
See more: korinman-stated-skein-survey, §4.4, prose.
Catalogue: qt-con-poisson-comodule-maps-on-relative-character-varieties-from-g. -/
private theorem mem_range_edge_iff_of_path {x y : F} (p : Path x y)
    (hp : ∀ t, p t ∈ ⋃ a, range (S.edge a)) (a : S.Edge) :
    x ∈ range (S.edge a) ↔ y ∈ range (S.edge a) := by
  obtain ⟨b, hb⟩ := path_subset_edge p hp
  have h : ∀ z ∈ range (S.edge b), z ∈ range (S.edge a) → a = b := by
    rintro _ ⟨u, rfl⟩ ⟨t, ht⟩
    exact congrArg Prod.fst (S.injective (a₁ := (a, t)) (a₂ := (b, u)) ht)
  have hx : x ∈ range (S.edge b) := by simpa only [Path.source] using hb 0
  have hy : y ∈ range (S.edge b) := by simpa only [Path.target] using hb 1
  exact ⟨fun h' => h x hx h' ▸ hy, fun h' => h y hy h' ▸ hx⟩

/-- Obligation of `representationArcLeftCoaction` and `representationArcRightCoaction`:
`det N = 1` in `O[SL₂]`, after any algebra map.
See more: korinman-stated-skein-survey, §4.4, prose.
Catalogue: qt-con-poisson-comodule-maps-on-relative-character-varieties-from-g. -/
private theorem det_map_coordinateRing {T : Type*} [CommRing T] [Algebra k T]
    (ψ : CoordinateRing Unit k →ₐ[k] T) :
    ((coordMatrix Unit k ()).map (ψ.comp (Ideal.Quotient.mkₐ k (detIdeal Unit k)))).det = 1 := by
  have h : Ideal.Quotient.mk (detIdeal Unit k) (coordMatrix Unit k ()).det = 1 := by
    rw [← map_one (Ideal.Quotient.mk (detIdeal Unit k))]
    exact Ideal.Quotient.eq.2 (Ideal.subset_span ⟨(), rfl⟩)
  rw [← AlgHom.mapMatrix_apply, ← AlgHom.map_det, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, h,
    map_one]

open Classical in
/-- Obligation of `representationArcLeftCoaction`:
`M(α) ↦ L(N)^{[t(α) ∈ a]} R(M(α)) L(S(N))^{[s(α) ∈ a]}` kills `representationIdeal`, for algebra
maps `L` out of `O[SL₂]` and `R` out of `O[R_SL₂(Σ)]`: `∆^L_a` descends.
See more: korinman-stated-skein-survey, §4.4, prose.
Catalogue: qt-con-poisson-comodule-maps-on-relative-character-varieties-from-g. -/
private theorem arcLeftCoaction_map_eq_zero {T : Type*} [CommRing T] [Algebra k T]
    (L : CoordinateRing Unit k →ₐ[k] T) (R : S.RepresentationCoordinateRing k →ₐ[k] T)
    (a : S.Edge) : ∀ r ∈ S.representationIdeal k,
      (aeval (Sum.elim (fun u => L (Ideal.Quotient.mk _ (X u)))
        fun α => R (Ideal.Quotient.mk _ (X α)))).comp (S.arcLeftCoaction k a) r = 0 := by
  set g := Sum.elim (fun u => L (Ideal.Quotient.mk (detIdeal Unit k) (X u)))
    fun α => R (Ideal.Quotient.mk (S.representationIdeal k) (X α))
  set N := (coordMatrix Unit k ()).map (L.comp (Ideal.Quotient.mkₐ k (detIdeal Unit k)))
  set R' := R.comp (Ideal.Quotient.mkₐ k (S.representationIdeal k))
  set P : F → Matrix (Fin 2) (Fin 2) T := fun v => if v ∈ range (S.edge a) then N else 1
  have hN : (aeval g).mapMatrix ((coordMatrix Unit k ()).map (rename Sum.inl)) = N := by
    ext i j
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, coordMatrix, Matrix.of_apply, rename_X,
      aeval_X, Sum.elim_inl, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, N, g]
  have key : ∀ α : 𝔸[F], (coordMatrix 𝔸[F] k α).map ((aeval g).comp (S.arcLeftCoaction k a)) =
      P α.2.1.as * (coordMatrix 𝔸[F] k α).map R' * (P α.1.as).adjugate := fun α => by
    have hM : (aeval g).mapMatrix ((coordMatrix 𝔸[F] k α).map (rename Sum.inr)) =
        (coordMatrix 𝔸[F] k α).map R' := by
      ext i j
      simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, coordMatrix, Matrix.of_apply, rename_X,
        aeval_X, Sum.elim_inr, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, R', g]
    have h : (coordMatrix 𝔸[F] k α).map ((aeval g).comp (S.arcLeftCoaction k a)) =
        (aeval g).mapMatrix ((if α.2.1.as ∈ range (S.edge a) then
          (coordMatrix Unit k ()).map (rename Sum.inl) else 1) *
          (coordMatrix 𝔸[F] k α).map (rename Sum.inr) *
          (if α.1.as ∈ range (S.edge a) then
            (coordMatrix Unit k ()).map (rename Sum.inl) else 1).adjugate) := by
      ext i j
      simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, coordMatrix, Matrix.of_apply,
        AlgHom.comp_apply, arcLeftCoaction, aeval_X]
    rw [h, map_mul, map_mul, AlgHom.map_adjugate, hM]
    simp only [P]
    split_ifs <;> simp only [hN, map_one]
  have hdet : ∀ v, (P v).det = 1 := fun v => by
    simp only [P]
    split_ifs
    exacts [det_map_coordinateRing L, Matrix.det_one]
  refine map_eq_zero_of_mem_representationIdeal _ (fun α => ?_) (fun x y z f h => ?_)
    (fun x y p hp => ?_)
  · rw [key, Matrix.det_mul, Matrix.det_mul, Matrix.det_adjugate, hdet, hdet,
      det_map_representationCoordinateRing, one_pow, mul_one, mul_one]
  · have hadj : (P y.as).adjugate * P y.as = 1 := by rw [Matrix.adjugate_mul, hdet, one_smul]
    rw [key, key, key, map_representationCoordinateRing_comp]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc _ (P y.as), hadj, Matrix.one_mul]
  · have hPx : P x = P y := by simp only [P, mem_range_edge_iff_of_path p hp a]
    rw [key, map_representationCoordinateRing_path _ p hp, Matrix.mul_one]
    change P y * (P x).adjugate = 1
    rw [hPx, Matrix.mul_adjugate, hdet, one_smul]

open Classical in
/-- Obligation of `representationArcRightCoaction`:
`M(α) ↦ L(S(N))^{[t(α) ∈ a]} R(M(α)) L(N)^{[s(α) ∈ a]}` kills `representationIdeal`, for algebra
maps `R` out of `O[R_SL₂(Σ)]` and `L` out of `O[SL₂]`: `∆^R_a` descends.
See more: korinman-stated-skein-survey, §4.4, prose.
Catalogue: qt-con-poisson-comodule-maps-on-relative-character-varieties-from-g. -/
private theorem arcRightCoaction_map_eq_zero {T : Type*} [CommRing T] [Algebra k T]
    (R : S.RepresentationCoordinateRing k →ₐ[k] T) (L : CoordinateRing Unit k →ₐ[k] T)
    (a : S.Edge) : ∀ r ∈ S.representationIdeal k,
      (aeval (Sum.elim (fun α => R (Ideal.Quotient.mk _ (X α)))
        fun u => L (Ideal.Quotient.mk _ (X u)))).comp (S.arcRightCoaction k a) r = 0 := by
  set g := Sum.elim (fun α => R (Ideal.Quotient.mk (S.representationIdeal k) (X α)))
    fun u => L (Ideal.Quotient.mk (detIdeal Unit k) (X u))
  set N := (coordMatrix Unit k ()).map (L.comp (Ideal.Quotient.mkₐ k (detIdeal Unit k)))
  set R' := R.comp (Ideal.Quotient.mkₐ k (S.representationIdeal k))
  set P : F → Matrix (Fin 2) (Fin 2) T := fun v => if v ∈ range (S.edge a) then N else 1
  have hN : (aeval g).mapMatrix ((coordMatrix Unit k ()).map (rename Sum.inr)) = N := by
    ext i j
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, coordMatrix, Matrix.of_apply, rename_X,
      aeval_X, Sum.elim_inr, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, N, g]
  have key : ∀ α : 𝔸[F], (coordMatrix 𝔸[F] k α).map ((aeval g).comp (S.arcRightCoaction k a)) =
      (P α.2.1.as).adjugate * (coordMatrix 𝔸[F] k α).map R' * P α.1.as := fun α => by
    have hM : (aeval g).mapMatrix ((coordMatrix 𝔸[F] k α).map (rename Sum.inl)) =
        (coordMatrix 𝔸[F] k α).map R' := by
      ext i j
      simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, coordMatrix, Matrix.of_apply, rename_X,
        aeval_X, Sum.elim_inl, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, R', g]
    have h : (coordMatrix 𝔸[F] k α).map ((aeval g).comp (S.arcRightCoaction k a)) =
        (aeval g).mapMatrix ((if α.2.1.as ∈ range (S.edge a) then
          ((coordMatrix Unit k ()).map (rename Sum.inr)).adjugate else 1) *
          (coordMatrix 𝔸[F] k α).map (rename Sum.inl) *
          (if α.1.as ∈ range (S.edge a) then
            (coordMatrix Unit k ()).map (rename Sum.inr) else 1)) := by
      ext i j
      simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, coordMatrix, Matrix.of_apply,
        AlgHom.comp_apply, arcRightCoaction, aeval_X]
    rw [h, map_mul, map_mul, hM]
    simp only [P]
    split_ifs <;> simp only [AlgHom.map_adjugate, hN, map_one, Matrix.adjugate_one]
  have hdet : ∀ v, (P v).det = 1 := fun v => by
    simp only [P]
    split_ifs
    exacts [det_map_coordinateRing L, Matrix.det_one]
  refine map_eq_zero_of_mem_representationIdeal _ (fun α => ?_) (fun x y z f h => ?_)
    (fun x y p hp => ?_)
  · rw [key, Matrix.det_mul, Matrix.det_mul, Matrix.det_adjugate, hdet, hdet,
      det_map_representationCoordinateRing, one_pow, mul_one, one_mul]
  · have hadj : P y.as * (P y.as).adjugate = 1 := by rw [Matrix.mul_adjugate, hdet, one_smul]
    rw [key, key, key, map_representationCoordinateRing_comp]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (P y.as), hadj, Matrix.one_mul]
  · have hPx : P x = P y := by simp only [P, mem_range_edge_iff_of_path p hp a]
    rw [key, map_representationCoordinateRing_path _ p hp, Matrix.mul_one]
    change (P y).adjugate * P x = 1
    rw [hPx, Matrix.adjugate_mul, hdet, one_smul]

end ArcCoactionObligations

/-- The comodule map `∆^L_a : O[R_SL₂(Σ)] → O[SL₂] ⊗ O[R_SL₂(Σ)]` of the bigon glued at `a`,
`∆^L_a(M(α)) = N^{[t(α) ∈ a]} ⊠ M(α) ⊠ S(N)^{[s(α) ∈ a]}`, descended from `arcLeftCoaction`.
See more: korinman-stated-skein-survey, §4.4, prose.
Catalogue: qt-con-poisson-comodule-maps-on-relative-character-varieties-from-g. -/
def representationArcLeftCoaction (a : S.Edge) : S.RepresentationCoordinateRing k →ₐ[k]
    CoordinateRing Unit k ⊗[k] S.RepresentationCoordinateRing k :=
  Ideal.Quotient.liftₐ _ _ <| arcLeftCoaction_map_eq_zero (k := k) (S := S)
    (T := CoordinateRing Unit k ⊗[k] S.RepresentationCoordinateRing k)
    Algebra.TensorProduct.includeLeft Algebra.TensorProduct.includeRight a

/-- The comodule map `∆^R_a : O[R_SL₂(Σ)] → O[R_SL₂(Σ)] ⊗ O[SL₂]` of the bigon glued at `a`,
`∆^R_a(M(α)) = S(N)^{[t(α) ∈ a]} ⊠ M(α) ⊠ N^{[s(α) ∈ a]}`, descended from `arcRightCoaction`.
See more: korinman-stated-skein-survey, §4.4, prose.
Catalogue: qt-con-poisson-comodule-maps-on-relative-character-varieties-from-g. -/
def representationArcRightCoaction (a : S.Edge) : S.RepresentationCoordinateRing k →ₐ[k]
    S.RepresentationCoordinateRing k ⊗[k] CoordinateRing Unit k :=
  Ideal.Quotient.liftₐ _ _ <| arcRightCoaction_map_eq_zero (k := k) (S := S)
    (T := S.RepresentationCoordinateRing k ⊗[k] CoordinateRing Unit k)
    Algebra.TensorProduct.includeLeft Algebra.TensorProduct.includeRight a

open Classical in
/-- `o(a) = +1` iff the orientation `ε a` of `a` (relative to `ϕ_a`) is the one induced by `o`.
See more: korinman-stated-skein-survey, Notations 4.35.
Catalogue: qt-not-notation-for-boundary-arc-orientation-signs-and-matrix-coeff. -/
def boundaryArcSign [FiniteDimensional ℝ E] [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F]
    [SecondCountableTopology F] [Fact (Module.finrank ℝ E = 2)]
    (o : ManifoldOrientation (𝓝.prod (modelWithCornersEuclideanHalfSpace 1)) (F × Icc (-1 : ℝ) 1))
    (ε : S.Edge → ℤˣ) (a : S.Edge) : ℤˣ :=
  if S.EdgeLT o a (S.edge a 0) (S.edge a 1) then ε a else -ε a

/-- `X_{α,i,j} : [ρ] ↦ ρ(α)_{ij}` (a regular function on `X_SL₂(Σ)` when `∂α ⊂ A`).
See more: korinman-stated-skein-survey, Notations 4.35.
Catalogue: qt-not-notation-for-boundary-arc-orientation-signs-and-matrix-coeff. -/
def matrixCoeff {x y : _root_.FundamentalGroupoid F} (α : x ⟶ y) (i j : Fin 2)
    (ρ : S.relativeRepresentationVariety k) : k :=
  (show SL(2, k) from ρ.1.map α) i j

/-- `U(α) = (X_{α,i,j})_{i,j}`.
See more: korinman-stated-skein-survey, Notations 4.35.
Catalogue: qt-not-notation-for-boundary-arc-orientation-signs-and-matrix-coeff. -/
def holonomyMatrix {x y : _root_.FundamentalGroupoid F} (α : x ⟶ y) :
    Matrix (Fin 2) (Fin 2) (S.relativeRepresentationVariety k → k) :=
  Matrix.of (S.matrixCoeff k α)

/-- The functions generated by the `X_{α,i,j}`, `∂α ⊂ A`: the domain of `{·,·}_o`.
See more: korinman-stated-skein-survey, Definition 4.26.
Catalogue: qt-def-goldman-bracket. -/
def arcCoefficientRing : Subalgebra k (S.relativeRepresentationVariety k → k) :=
  Algebra.adjoin k {f | ∃ (x y : _root_.FundamentalGroupoid F) (α : x ⟶ y) (i j : Fin 2),
    x.as ∈ ⋃ a, range (S.edge a) ∧ y.as ∈ ⋃ a, range (S.edge a) ∧ f = S.matrixCoeff k α i j}

variable {S k} in
/-- `D_v(Y) = ∂ₜ (ρ(α₊)(1 + tY)ρ(α₋))_{ij}`, `c = α₋α₊` cut at `c(s)`: `(X_{f,α}(v), ·)`.
See more: korinman-stated-skein-survey, Definition 4.26.
Catalogue: qt-def-goldman-bracket. -/
def arcVariation (ρ : S.relativeRepresentationVariety k) {x y : F} (c : Path x y) (s : I)
    (i j : Fin 2) : sl (Fin 2) k →ₗ[k] k :=
  let hol := fun {u v : F} (p : Path u v) => ((show SL(2, k) from ρ.1.map
    (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk p))) : Matrix (Fin 2) (Fin 2) k)
  Matrix.entryLinearMap k k i j ∘ₗ LinearMap.mulLeft k (hol (c.truncateOfLE s.2.2)) ∘ₗ
    LinearMap.mulRight k (hol (c.truncateOfLE s.2.1)) ∘ₗ (sl (Fin 2) k).incl.toLinearMap

end ArcMarkedSurface
