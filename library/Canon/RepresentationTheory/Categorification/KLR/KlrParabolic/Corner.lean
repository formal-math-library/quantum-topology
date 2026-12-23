import Canon.RepresentationTheory.Categorification.KLR.KlrParabolic

noncomputable section

open QuiverHecke TensorProduct

namespace SimpleGraph

variable {I : Type*} (G : SimpleGraph I) (k : Type*) [CommRing k]

/-- The corner `R(ν) = 1_ν H 1_ν` of the hull `H` on `|ν|` strands over `k`, as a non-unital
`k`-subalgebra: the `x` with `1_ν x = x` (`1_ν` is a central idempotent, so `1_ν H 1_ν = 1_ν H`).
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.5,
p. 25, prose. -/
def klrCorner (ν : I →₀ ℕ) : NonUnitalSubalgebra k (G.KlrHull k ν.degree) where
  carrier := {x | G.klrUnit k ν * x = x}
  add_mem' {a b} ha hb := by
    change G.klrUnit k ν * a = a at ha
    change G.klrUnit k ν * b = b at hb
    change G.klrUnit k ν * (a + b) = a + b
    rw [mul_add, ha, hb]
  zero_mem' := mul_zero (G.klrUnit k ν)
  mul_mem' {a b} ha _ := by
    change G.klrUnit k ν * a = a at ha
    change G.klrUnit k ν * (a * b) = a * b
    rw [← mul_assoc, ha]
  smul_mem' c a ha := by
    change G.klrUnit k ν * a = a at ha
    change G.klrUnit k ν * (c • a) = c • a
    rw [mul_smul_comm, ha]

variable {G k}

/-- Membership in the corner: `1_ν x = x`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.5,
p. 25, prose. -/
theorem mem_klrCorner {ν : I →₀ ℕ} {x : G.KlrHull k ν.degree} :
    x ∈ G.klrCorner k ν ↔ G.klrUnit k ν * x = x :=
  Iff.rfl

/-- A generator with labels in `Seq(ν)` lies in the corner `R(ν)`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.5,
p. 25, prose. -/
theorem gen_mem_klrCorner {ν : I →₀ ℕ} (g : Gen I ν.degree) (hg : g.labels ∈ KLR.seq ν.degree ν) :
    (Hull.gen _ _ ∅ g : G.KlrHull k ν.degree) ∈ G.klrCorner k ν := by
  classical
  rw [mem_klrCorner, klrUnit_mul_gen, if_pos hg]

variable (G k) in
/-- The inclusion of the corner `R(ν)` into the hull, as a `k`-linear map.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.5,
p. 25, prose. -/
def klrCornerIncl (ν : I →₀ ℕ) : G.klrCorner k ν →ₗ[k] G.KlrHull k ν.degree where
  toFun x := x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (G k) in
/-- The inclusion `R(ν) ⊗ R(ν′) → H ⊗ H` of the tensor product of the corners, `k`-linear.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.6,
unnumbered, p. 31 (cited, not quoted). -/
def klrCornerTensorIncl (ν ν' : I →₀ ℕ) :
    G.klrCorner k ν ⊗[k] G.klrCorner k ν' →ₗ[k] G.KlrHull k ν.degree ⊗[k] G.KlrHull k ν'.degree :=
  TensorProduct.map (G.klrCornerIncl k ν) (G.klrCornerIncl k ν')

/-- The inclusion of `R(ν) ⊗ R(ν′)` into `H ⊗ H` on pure tensors.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.6,
unnumbered, p. 31. -/
theorem klrCornerTensorIncl_tmul {ν ν' : I →₀ ℕ} (x : G.klrCorner k ν) (y : G.klrCorner k ν') :
    G.klrCornerTensorIncl k ν ν' (x ⊗ₜ y) =
      (x : G.KlrHull k ν.degree) ⊗ₜ (y : G.KlrHull k ν'.degree) :=
  TensorProduct.map_tmul _ _ x y

/-- The inclusion of `R(ν) ⊗ R(ν′)` into `H ⊗ H` is multiplicative.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.6,
unnumbered, p. 31. -/
theorem klrCornerTensorIncl_mul {ν ν' : I →₀ ℕ} (z w : G.klrCorner k ν ⊗[k] G.klrCorner k ν') :
    G.klrCornerTensorIncl k ν ν' (z * w) =
      G.klrCornerTensorIncl k ν ν' z * G.klrCornerTensorIncl k ν ν' w := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [zero_mul, LinearMap.map_zero]
  | add a b ha hb => simp only [add_mul, LinearMap.map_add, ha, hb]
  | tmul x y =>
    induction w using TensorProduct.induction_on with
    | zero => simp only [mul_zero, LinearMap.map_zero]
    | add a b ha hb => simp only [mul_add, LinearMap.map_add, ha, hb]
    | tmul x' y' =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, klrCornerTensorIncl_tmul, klrCornerTensorIncl_tmul,
        klrCornerTensorIncl_tmul, Algebra.TensorProduct.tmul_mul_tmul]
      rfl

/-- Juxtaposing a sequence of `Seq(ν)` and one of `Seq(ν′)` gives one of `Seq(ν + ν′)`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.6,
unnumbered, p. 31 (cited, not quoted). -/
theorem juxt_mem_seq {ν ν' μ : I →₀ ℕ} (h : ν + ν' = μ) {i : Fin ν.degree → I}
    {j : Fin ν'.degree → I} (hi : i ∈ KLR.seq _ ν) (hj : j ∈ KLR.seq _ ν') :
    juxt (degree_add_eq h) i j ∈ KLR.seq μ.degree μ := by
  have hi' : Finset.univ.val.map i = Finsupp.toMultiset ν := hi
  have hj' : Finset.univ.val.map j = Finsupp.toMultiset ν' := hj
  change Finset.univ.val.map (Fin.append i j ∘ Fin.cast (degree_add_eq h).symm) = _
  rw [Fin.univ_val_map] at hi' hj' ⊢
  rw [← show Finsupp.toMultiset (ν + ν') = Finsupp.toMultiset μ by rw [h], map_add, ← hi',
    ← hj', Multiset.coe_add, ← List.ofFn_fin_append]
  exact congrArg _ (List.ofFn_congr (degree_add_eq h) (Fin.append i j)).symm

namespace KlrParabolicInclusion

variable {ν ν' μ : I →₀ ℕ} {h : ν + ν' = μ} (ι : G.KlrParabolicInclusion k ν ν' μ h)

/-- `1_μ ι(1) = ι(1)`: `ι(1) = Σ_{i ∈ Seq(ν), j ∈ Seq(ν′)} 1_{ij}` and `ij ∈ Seq(μ)`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.6,
unnumbered, p. 31 (cited, not quoted). -/
theorem klrUnit_mul_toHom_one_eq : G.klrUnit k μ * ι.toHom 1 = ι.toHom 1 := by
  classical
  rw [Algebra.TensorProduct.one_def, ι.map_unit_left, ι.map_unit_right, klrUnit_eq_sum G k ν,
    klrUnit_eq_sum G k ν', sum_tmul, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [tmul_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hi' := (Set.Finite.mem_toFinset _).1 hi
  have hj' := (Set.Finite.mem_toFinset _).1 hj
  rw [ι.map_sideLeft (.idem i) j hi' hj']
  change G.klrUnit k μ * Hull.gen _ _ ∅ (.idem (juxt (degree_add_eq h) i j)) =
    Hull.gen _ _ ∅ (.idem (juxt (degree_add_eq h) i j))
  rw [klrUnit_mul_gen_idem, if_pos (juxt_mem_seq h hi' hj')]

/-- Every value of `ι` lies in the corner `R(μ)`: `1_μ ι(z) = ι(z)`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.6,
unnumbered, p. 31 (cited, not quoted). -/
theorem klrUnit_mul_toHom (z : G.KlrHull k ν.degree ⊗[k] G.KlrHull k ν'.degree) :
    G.klrUnit k μ * ι.toHom z = ι.toHom z := by
  rw [← one_mul z, map_mul, ← mul_assoc, klrUnit_mul_toHom_one_eq]

/-- `ι` on the tensor product of the corners commutes with scalars.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.6,
unnumbered, p. 31 (cited, not quoted). -/
theorem cornerHom_smul_aux (c : k) (z : G.klrCorner k ν ⊗[k] G.klrCorner k ν') :
    ι.toHom (G.klrCornerTensorIncl k ν ν' (c • z)) =
      c • ι.toHom (G.klrCornerTensorIncl k ν ν' z) := by
  rw [LinearMap.map_smul, ι.map_smul]

/-- `ι` on the tensor product of the corners kills `0`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.6,
unnumbered, p. 31 (cited, not quoted). -/
theorem cornerHom_zero_aux : ι.toHom (G.klrCornerTensorIncl k ν ν' 0) = 0 := by
  rw [LinearMap.map_zero, map_zero]

/-- `ι` on the tensor product of the corners is additive.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.6,
unnumbered, p. 31 (cited, not quoted). -/
theorem cornerHom_add_aux (z w : G.klrCorner k ν ⊗[k] G.klrCorner k ν') :
    ι.toHom (G.klrCornerTensorIncl k ν ν' (z + w)) =
      ι.toHom (G.klrCornerTensorIncl k ν ν' z) + ι.toHom (G.klrCornerTensorIncl k ν ν' w) := by
  rw [LinearMap.map_add, map_add]

/-- `ι` on the tensor product of the corners is multiplicative.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.6,
unnumbered, p. 31 (cited, not quoted). -/
theorem cornerHom_mul_aux (z w : G.klrCorner k ν ⊗[k] G.klrCorner k ν') :
    ι.toHom (G.klrCornerTensorIncl k ν ν' (z * w)) =
      ι.toHom (G.klrCornerTensorIncl k ν ν' z) * ι.toHom (G.klrCornerTensorIncl k ν ν' w) := by
  rw [klrCornerTensorIncl_mul, map_mul]

/-- A parabolic inclusion restricted to the corners, `R(ν) ⊗ R(ν′) → R(μ)`: multiplicative and
`k`-linear.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.6,
unnumbered, p. 31. -/
def cornerHom : G.klrCorner k ν ⊗[k] G.klrCorner k ν' →ₙₐ[k] G.klrCorner k μ where
  toFun z := ⟨ι.toHom (G.klrCornerTensorIncl k ν ν' z), ι.klrUnit_mul_toHom _⟩
  map_smul' c z := Subtype.ext (ι.cornerHom_smul_aux c z)
  map_zero' := Subtype.ext (ι.cornerHom_zero_aux)
  map_add' z w := Subtype.ext (ι.cornerHom_add_aux z w)
  map_mul' z w := Subtype.ext (ι.cornerHom_mul_aux z w)

/-- `cornerHom` on pure tensors: `ι(x ⊗ y)`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.6,
unnumbered, p. 31 (cited, not quoted). -/
theorem cornerHom_tmul (x : G.klrCorner k ν) (y : G.klrCorner k ν') :
    (ι.cornerHom (x ⊗ₜ y) : G.KlrHull k μ.degree) =
      ι.toHom ((x : G.KlrHull k ν.degree) ⊗ₜ (y : G.KlrHull k ν'.degree)) := by
  change ι.toHom (G.klrCornerTensorIncl k ν ν' (x ⊗ₜ y)) = _
  rw [klrCornerTensorIncl_tmul]

end KlrParabolicInclusion

variable {ν ν' μ : I →₀ ℕ}

end SimpleGraph
