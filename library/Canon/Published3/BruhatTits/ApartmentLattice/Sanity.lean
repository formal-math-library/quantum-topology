import Canon.Published3.BruhatTits.ApartmentLattice
import Canon.BruhatTits.Tree
import Canon.Lemmas.BruhatTits.Vertex

/-!
# Tests for `Canon.Published3.BruhatTits.ApartmentLattice`

Throughout `R` is a discrete valuation ring with fraction field `K` and uniformiser `ϖ`.

* For the standard basis, a vector lies in the lattice with exponents `m` when its coordinates `v_j`
  are multiples of `ϖ ^ m_j`; the exponents `0` give the standard lattice.

In the plane, where the building is a tree:

* Not every lattice belongs to the standard basis.
* The lattices of a basis are ordered by their exponents, and multiplication by `ϖ` adds one to
  both.
* Their classes are told apart by the difference of the exponents, and the distance of two of them
  in the Bruhat–Tits tree is the absolute value of the difference of these numbers.
* Any two vertices are the classes of two lattices of one basis.
-/

namespace Published3.BruhatTits.ApartmentLatticeSanity

open BruhatTitsB Pointwise

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- The lattice is spanned by two vectors. -/
theorem apartmentLattice_eq_span (f : Module.Basis (Fin 2) K (Fin 2 → K)) {ϖ : R}
    (hϖ : Irreducible ϖ) (m : Fin 2 → ℤ) :
    (apartmentLattice f hϖ m).1 =
      Submodule.span R {algebraMap R K ϖ ^ m 0 • f 0, algebraMap R K ϖ ^ m 1 • f 1} := by
  refine congrArg (Submodule.span R) (Set.ext fun v => ?_)
  simp only [Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact or_congr eq_comm eq_comm

/-- The lattices of a basis are the images of those of the standard basis under an invertible
matrix. -/
theorem exists_eq_mapMat (f : Module.Basis (Fin 2) K (Fin 2 → K)) {ϖ : R} (hϖ : Irreducible ϖ) :
    ∃ g : Matrix.GeneralLinearGroup (Fin 2) K, ∀ m : Fin 2 → ℤ,
      (apartmentLattice f hϖ m).1 = mapMat g.1 (diagLattice ϖ (m 0) (m 1)) := by
  have hf : LinearIndependent K ![f 0, f 1] := by
    convert f.linearIndependent
    ext j
    fin_cases j <;> rfl
  obtain ⟨g, hg⟩ := exists_gl_eq_of_linearIndependent hf
  exact ⟨g, fun m => by rw [apartmentLattice_eq_span, span_pair_smul_eq_mapMat, ← hg]⟩

/-! ### The standard basis -/

/-- For the standard basis, a vector lies in the lattice when its coordinates are multiples of the
powers of `ϖ`. -/
theorem mem_apartmentLattice_standard {n : ℕ} {ϖ : R} (hϖ : Irreducible ϖ) (m : Fin n → ℤ)
    (v : Fin n → K) :
    v ∈ (apartmentLattice (Pi.basisFun K (Fin n)) hϖ m).1 ↔
      ∀ j, ∃ r : R, v j = algebraMap R K ϖ ^ m j * algebraMap R K r := by
  refine (Submodule.mem_span_range_iff_exists_fun R).trans ?_
  have h : ∀ r : Fin n → R, ∑ j, r j • algebraMap R K ϖ ^ m j • Pi.basisFun K (Fin n) j = v ↔
      ∀ j, v j = algebraMap R K ϖ ^ m j * algebraMap R K (r j) := fun r => by
    rw [funext_iff]
    refine forall_congr' fun j => ?_
    simp [Finset.sum_apply, Pi.single_apply, Algebra.smul_def, mul_comm, eq_comm]
  exact (exists_congr h).trans ⟨fun ⟨r, hr⟩ j => ⟨r j, hr j⟩, fun h =>
    ⟨fun j => (h j).choose, fun j => (h j).choose_spec⟩⟩

/-- The exponents `0` and the standard basis give the standard lattice `Rⁿ`. -/
theorem apartmentLattice_standard_zero {n : ℕ} {ϖ : R} (hϖ : Irreducible ϖ) (v : Fin n → K) :
    v ∈ (apartmentLattice (Pi.basisFun K (Fin n)) hϖ 0).1 ↔
      ∀ j, v j ∈ Set.range (algebraMap R K) := by
  rw [mem_apartmentLattice_standard]
  exact forall_congr' fun j => exists_congr fun r => by simp [eq_comm]

/-- The lattice spanned by `(1, ϖ⁻¹)` and `(0, 1)` does not belong to the standard basis. -/
theorem exists_ne_apartmentLattice_standard {ϖ : R} (hϖ : Irreducible ϖ) :
    ∃ L : Lattice R K, L.1 = Submodule.span R {![1, (algebraMap R K ϖ)⁻¹], ![0, 1]} ∧
      ∀ m, apartmentLattice (Pi.basisFun K (Fin 2)) hϖ m ≠ L := by
  have hf : LinearIndependent K ![![1, (algebraMap R K ϖ)⁻¹], ![0, 1]] := by
    refine LinearIndependent.pair_iff.2 fun s t h => ?_
    have h0 : s = 0 := by simpa using congrFun h 0
    exact ⟨h0, by simpa [h0] using congrFun h 1⟩
  obtain ⟨L, hL⟩ := exists_lattice_span_pair (R := R) hϖ hf 0 0
  rw [zpow_zero, one_smul, one_smul] at hL
  refine ⟨L, hL, fun m hm => ?_⟩
  have h1 : ![1, (algebraMap R K ϖ)⁻¹] ∈ (apartmentLattice (Pi.basisFun K (Fin 2)) hϖ m).1 := by
    rw [hm, hL]
    exact Submodule.subset_span (Or.inl rfl)
  obtain ⟨r, hr⟩ := (mem_apartmentLattice_standard hϖ m _).1 h1 1
  have h2 : ![0, (algebraMap R K ϖ)⁻¹] ∈ (apartmentLattice (Pi.basisFun K (Fin 2)) hϖ m).1 :=
    (mem_apartmentLattice_standard hϖ m _).2 (Fin.forall_fin_two.2 ⟨⟨0, by simp⟩, ⟨r, hr⟩⟩)
  rw [hm, hL] at h2
  obtain ⟨x, y, hxy⟩ := Submodule.mem_span_pair.1 h2
  have hx : algebraMap R K x = 0 := by simpa [Algebra.smul_def] using congrFun hxy 0
  have hy : algebraMap R K y = algebraMap R K ϖ ^ (-1 : ℤ) := by
    simpa [Algebra.smul_def, hx] using congrFun hxy 1
  have h3 := (zpow_mem_range_iff (K := K) hϖ (-1)).1 ⟨y, hy⟩
  omega

/-! ### The lattices of one basis -/

/-- The lattices of a basis are ordered by their exponents. -/
theorem apartmentLattice_le_iff (f : Module.Basis (Fin 2) K (Fin 2 → K)) {ϖ : R}
    (hϖ : Irreducible ϖ) (m m' : Fin 2 → ℤ) :
    (apartmentLattice f hϖ m).1 ≤ (apartmentLattice f hϖ m').1 ↔ m' ≤ m := by
  obtain ⟨g, hg⟩ := exists_eq_mapMat f hϖ
  rw [hg, hg, mapMat_le_mapMat_iff, diagLattice_le_diagLattice_iff hϖ, Pi.le_def,
    Fin.forall_fin_two]

/-- Multiplication by `ϖ` adds one to both exponents. -/
theorem smul_apartmentLattice (f : Module.Basis (Fin 2) K (Fin 2 → K)) {ϖ : R}
    (hϖ : Irreducible ϖ) (m : Fin 2 → ℤ) :
    algebraMap R K ϖ • (apartmentLattice f hϖ m).1 = (apartmentLattice f hϖ (m + 1)).1 := by
  obtain ⟨g, hg⟩ := exists_eq_mapMat f hϖ
  have h := zpow_smul_diagLattice (algebraMap_irreducible_ne_zero (K := K) hϖ) 1 (m 0) (m 1)
  rw [zpow_one] at h
  rw [hg, hg, ← mapMat_smul, h]
  rfl

/-- The classes of two lattices of a basis agree exactly when the differences of their exponents
do. -/
theorem mk_apartmentLattice_eq_iff (f : Module.Basis (Fin 2) K (Fin 2 → K)) {ϖ : R}
    (hϖ : Irreducible ϖ) (m m' : Fin 2 → ℤ) :
    Vertex.mk (apartmentLattice f hϖ m) = Vertex.mk (apartmentLattice f hϖ m') ↔
      m 1 - m 0 = m' 1 - m' 0 := by
  obtain ⟨g, hg⟩ := exists_eq_mapMat f hϖ
  refine Vertex.mk_eq_mk_iff.trans ?_
  rw [hg, hg, exists_smul_mapMat_diagLattice_eq_iff hϖ]

/-- The distance in the Bruhat–Tits tree of the classes of two lattices of a basis. -/
theorem dist_apartmentLattice (f : Module.Basis (Fin 2) K (Fin 2 → K)) {ϖ : R}
    (hϖ : Irreducible ϖ) (m m' : Fin 2 → ℤ) :
    (tree R K).dist (Vertex.mk (apartmentLattice f hϖ m)) (Vertex.mk (apartmentLattice f hϖ m')) =
      ((m 1 - m 0) - (m' 1 - m' 0)).natAbs := by
  obtain ⟨g, hg⟩ := exists_eq_mapMat f hϖ
  exact tree_dist_mk_mapMat_diagLattice hϖ g _ _ (hg m) (hg m')

/-- Any two vertices of the Bruhat–Tits tree are the classes of two lattices of one basis. -/
theorem exists_mk_apartmentLattice_eq {ϖ : R} (hϖ : Irreducible ϖ) (x y : Vertex R K) :
    ∃ (f : Module.Basis (Fin 2) K (Fin 2 → K)) (m m' : Fin 2 → ℤ),
      Vertex.mk (apartmentLattice f hϖ m) = x ∧ Vertex.mk (apartmentLattice f hϖ m') = y := by
  obtain ⟨f₁, f₂, n, L, L', hf, rfl, rfl, hL, hL'⟩ := exists_apartment hϖ x y
  refine ⟨basisOfLinearIndependentOfCardEqFinrank hf (by simp), ![0, 0], ![0, n],
    congrArg _ (Subtype.ext ?_), congrArg _ (Subtype.ext ?_)⟩
  · rw [apartmentLattice_eq_span, hL]
    simp
  · rw [apartmentLattice_eq_span, hL']
    simp

end Published3.BruhatTits.ApartmentLatticeSanity
