/-
Tests for the quantum seed of a triangulation with numbered arcs.
-/
import Canon.Lemmas.Cluster.FrameMonomial
import Canon.Skein.Muller.Cluster.Sanity
import Canon.Skein.Muller.LaurentClusterMonomial.Sanity
import Canon.Skein.Muller.SeedOfTriangulation

/-!
# Tests for the quantum seed of a triangulation with numbered arcs

## The Laurent monomial

* Values: the exponent `0` gives `1`, a basis vector gives the variable, two variables give the
  product `y₀ ^ a * y₁ ^ b` with the power `v ^ (-Λ 0 1 * a * b)` in front.
* In every quantum seed with numbered indices the toric frame is the Laurent monomial in the
  cluster variables, normalised by the compatibility matrix.

## The triple of a triangulation

* A seed is the triple of a triangulation exactly when it has the shape of
  `Skein.MullerSkein.IsTriangulationSeed.IsSeedOf`, which asks the frame on basis vectors only.
* The square cut by a diagonal: its seed in the quantum torus of its orientation matrix is the
  triple of the square; the values of the exchangeable set, of the exchange matrix, of the
  compatibility matrix and of the frame at the vector of the sides `1` and `4`.
* Seeds of the square that are not the triple of the square.

## The quantum seed of a triangulation of a marked surface

* It is the seed of the triangulation in the sense of `Skein.MullerSkein.IsTriangulationSeed`.
* The exchangeable indices, the entries of the two matrices and the constant `4` of
  compatibility; the frame at a basis vector is the image of every class of the arc; at an
  exponent without negative entries it is the image of Muller's product formula in the skein
  algebra; at a difference `β' - β` it is `v ^ Λ(β, β')` times the inverse of the monomial of `β`
  times the monomial of `β'`; at the sum of two basis vectors it is the renormalised product.
* Uniqueness; existence once the skein algebra sits in the quantum torus of the orientation
  matrix.
* The link with `Skein.MullerSkein.IsLaurentClusterMonomial`: the frame at `α` is the Laurent
  cluster monomial `[Δ ^ α]` of the triangulation, and no other element.
* The sign of the compatibility matrix against the product of the skein algebra, with no
  hypothesis: on the disc with three marked points the classes of the chords `0` and `1` satisfy
  `x₀ * x₁ = q⁻¹ • (x₁ * x₀)`, the entry of the compatibility matrix at `0, 1` is `-1`, and the
  two cluster variables quasi-commute in the same way.
* The disc with three and with four marked points: a seed is the quantum seed of the
  triangulation exactly when it is the triple with the classes of the chords; the values for the
  disc with four marked points.
* Non-examples: a mutation of the seed, the reversed orientation, the half-plane filled by one
  triangle, the empty surface.
-/

namespace Skein.SeedOfTriangulationSanity

open Skein.MullerSkein Skein.MullerSkein.IsQuantumSeedOfTriangulation
  Skein.MullerSkein.IsTriangulationSeed Cluster Matrix Surface

/-! ### The Laurent monomial -/

section

variable {k : Type*} [CommRing k] (v : kˣ) {K : Type*} [DivisionRing K] [Algebra k K] {N : ℕ}
  (Λ : Matrix (Fin N) (Fin N) ℤ) (y : Fin N → K)

/-- The `laurentMonomial` with exponent `0` is `1`. -/
theorem laurentMonomial_zero : laurentMonomial v Λ y 0 = 1 := by
  simp [laurentMonomial, List.ofFn_const]

/-- The `laurentMonomial` with a basis vector as exponent is the variable of that index: no
power of `v` appears. -/
theorem laurentMonomial_single (e : Fin N) : laurentMonomial v Λ y (Pi.single e 1) = y e := by
  have h0 : (∑ i, ∑ j, if i < j then
      Λ i j * (Pi.single e 1 : Fin N → ℤ) i * (Pi.single e 1 : Fin N → ℤ) j else 0) = 0 := by
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    split_ifs with hij
    · by_cases hi : i = e
      · have hj : j ≠ e := fun hj => hij.ne (hi.trans hj.symm)
        rw [Pi.single_eq_of_ne hj, mul_zero]
      · rw [Pi.single_eq_of_ne hi, mul_zero, zero_mul]
    · rfl
  rw [laurentMonomial, h0, neg_zero, zpow_zero, one_smul, List.prod_ofFn_zpow_single]

/-- The `laurentMonomial` in two variables: the ordered product `y₀ ^ a * y₁ ^ b` with the
power `v ^ (-Λ 0 1 * a * b)` in front. -/
theorem laurentMonomial_two (Λ : Matrix (Fin 2) (Fin 2) ℤ) (y : Fin 2 → K) (a b : ℤ) :
    laurentMonomial v Λ y ![a, b] = (v ^ (-(Λ 0 1 * a * b))) • (y 0 ^ a * y 1 ^ b) := by
  simp [laurentMonomial, Fin.sum_univ_two, List.ofFn_succ]

/-- In a quantum seed with numbered indices the toric frame is the `laurentMonomial` in the
cluster variables, normalised by the compatibility matrix. -/
theorem laurentMonomial_frame {ex : Finset (Fin N)} (Sd : QuantumSeed v K ex) (α : Fin N → ℤ) :
    laurentMonomial v Sd.Λ (fun e => Sd.M (Pi.single e 1)) α = Sd.M α :=
  (Sd.M_eq_smul_prod_ofFn α).symm

end

/-! ### The triple of a triangulation -/

section

variable {k : Type*} [CommRing k] {v : kˣ} {K : Type*} [DivisionRing K] [Algebra k K]
  {S : Type*} [TopologicalSpace S] {F : Type*} [Fintype F] {N : ℕ} {ex : Finset (Fin N)}
  {Sd : QuantumSeed v K ex} {T : IdealTriangulation S F (Fin N)} {y : Fin N → K}

/-- The link with the seed of a triangulation whose arcs are not numbered: a quantum seed is the
`IsTriple` of a triangulation and a family exactly when it has the shape `IsSeedOf`, which asks
the value of the toric frame on the basis vectors only. -/
theorem isTriple_iff_isSeedOf : IsTriple Sd T y ↔ IsSeedOf Sd T y := by
  constructor
  · rintro ⟨hex, hB, hΛ, hM⟩
    refine ⟨hex, fun i j hj hj' => ?_, hΛ, fun e => ?_⟩
    · rw [hB]
      rfl
    · rw [hM, laurentMonomial_single]
  · rintro ⟨hex, hB, hΛ, hM⟩
    refine ⟨hex, ?_, hΛ, fun α => ?_⟩
    · ext i j
      exact hB i j ((hex j).1 j.2) j.2
    · have hy : (fun e => Sd.M (Pi.single e 1)) = y := funext hM
      rw [← laurentMonomial_frame v Sd α, hΛ, hy]

/-- The exchange matrix of an `IsTriple` is made of the columns of the skew-adjacency matrix at
the exchangeable indices. -/
theorem isTriple_B_apply (h : IsTriple Sd T y) (i : Fin N) (j : ex) :
    Sd.B i j = T.skewAdjacency i j := by
  rw [h.2.1]
  rfl

/-- The cluster variables of an `IsTriple` are the members of the family. -/
theorem isTriple_M_single (h : IsTriple Sd T y) (e : Fin N) : Sd.M (Pi.single e 1) = y e := by
  rw [h.2.2.2, laurentMonomial_single]

/-- The frame of an `IsTriple` at an exponent without negative entries: the ordered product of
the natural powers of the family, with the normalising power of `v`. -/
theorem isTriple_M_natCast (h : IsTriple Sd T y) (β : Fin N → ℕ) :
    Sd.M (fun i => (β i : ℤ)) =
      (v ^ (-∑ i, ∑ j, if i < j then T.orientationMatrix i j * β i * β j else 0)) •
        (List.ofFn fun i => y i ^ β i).prod := by
  rw [h.2.2.2, laurentMonomial]
  simp only [zpow_natCast]

end

/-! ### The square -/

section

variable {k : Type*} [CommRing k] [IsDomain k] (v : kˣ)

/-- The real example: the quantum seed of the square cut by a diagonal, in the skew field of
fractions of the quantum torus of its orientation matrix, is the `IsTriple` of the square, with
the generators of the quantum torus as the family. -/
theorem isTriple_squareSeed :
    IsTriple (SquareSeed.seed v) SquareSeed.square
      (fun e => TorusModel.monomial v SquareSeed.Λ (Pi.single e 1)) :=
  isTriple_iff_isSeedOf.2 (MullerClusterSanity.SeedOf.isSeedOf_squareSeed v)

/-- A non-example: the seed of the square is not the `IsTriple` of the square with the squares
of its cluster variables as the family. -/
theorem not_isTriple_squares :
    ¬ IsTriple (SquareSeed.seed v) SquareSeed.square
      (fun e => TorusModel.monomial v SquareSeed.Λ (Pi.single e 2)) :=
  fun h => MullerClusterSanity.SeedOf.not_isSeedOf_squares v (isTriple_iff_isSeedOf.1 h)

/-- A non-example: a seed with the exchange matrix of the square and twice its orientation
matrix as compatibility matrix is not the `IsTriple` of the square. -/
theorem not_isTriple_double :
    ¬ IsTriple (TorusModel.seed v SquareSeed.B (2 • SquareSeed.Λ) (by decide)
      MullerClusterSanity.SeedOf.two_smul_Λ_skew ⟨fun _ => 8, by decide, by decide⟩)
      SquareSeed.square (fun e => TorusModel.monomial v (2 • SquareSeed.Λ) (Pi.single e 1)) :=
  fun h => MullerClusterSanity.SeedOf.not_isSeedOf_double v (isTriple_iff_isSeedOf.1 h)

end

section

variable {k : Type*} [CommRing k] {v : kˣ} {K : Type*} [DivisionRing K] [Algebra k K]
  {ex : Finset (Fin 5)} {Sd : QuantumSeed v K ex} {y : Fin 5 → K}

/-- The `IsTriple` of the square has the diagonal as its only exchangeable index. -/
theorem isTriple_square_ex (h : IsTriple Sd SquareSeed.square y) : ex = {0} :=
  MullerClusterSanity.SeedOf.square_ex (isTriple_iff_isSeedOf.1 h)

/-- The exchange matrix of the `IsTriple` of the square has the single column
`0, -1, 1, -1, 1`. -/
theorem isTriple_square_B (h : IsTriple Sd SquareSeed.square y) (j : ex) :
    (fun i => Sd.B i j) = ![0, -1, 1, -1, 1] :=
  MullerClusterSanity.SeedOf.square_B (isTriple_iff_isSeedOf.1 h) j

/-- The frame of the `IsTriple` of the square at the vector of the sides `1` and `4`, whose
entry of the orientation matrix is `1`: the product of the two variables times `v⁻¹`. -/
theorem isTriple_square_M_one_four (h : IsTriple Sd SquareSeed.square y) :
    Sd.M (Pi.single 1 1 + Pi.single 4 1) = (v ^ (-1 : ℤ)) • (y 1 * y 4) := by
  have h1 := MullerClusterSanity.SeedOf.M_single_add_single (isTriple_iff_isSeedOf.1 h) 1 4
  have h2 : SquareSeed.square.orientationMatrix = SquareSeed.Λ := SquareSeed.orientationMatrix_side
  have h3 : SquareSeed.Λ 1 4 = 1 := by decide
  rw [h2, h3] at h1
  exact h1

end

/-! ### The quantum seed of a triangulation of a marked surface -/

section

open scoped Manifold ContDiff

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F : Type*} [Fintype F] {N : ℕ} {R : Type*} [CommRing R]
  {K : Type*} [DivisionRing K] [Algebra R K] {o : Manifold.Orientation (𝓡∂ 2) S} {v : Rˣ}
  {U : TopologicalSpace.Opens S} {T : IdealTriangulation U F (Fin N)}
  {φ : MullerSkein o ((U : Set S)ᶜ) R (v ^ 2) →ₐ[R] K} {ex : Finset (Fin N)}
  {Sd : QuantumSeed v K ex}

/-- The link: for a triangulation with numbered arcs, a quantum seed is the quantum seed of the
triangulation exactly when it is the seed of the triangulation in the sense of
`Skein.MullerSkein.IsTriangulationSeed`, which is stated for arcs that are not numbered and
asks the value of the toric frame on the basis vectors only. -/
theorem isQuantumSeedOfTriangulation_iff_isTriangulationSeed :
    IsQuantumSeedOfTriangulation o v T φ Sd ↔ IsTriangulationSeed o v T φ Sd := by
  unfold IsQuantumSeedOfTriangulation IsTriangulationSeed
  simp only [isTriple_iff_isSeedOf]

/-- The exchangeable indices of the quantum seed of a triangulation are the arcs that are not
boundary arcs. -/
theorem mem_ex_iff (h : IsQuantumSeedOfTriangulation o v T φ Sd) (e : Fin N) :
    e ∈ ex ↔ ¬ T.IsBoundaryEdge e := by
  have h1 := MullerClusterSanity.not_mem_ex_iff_isBoundaryEdge
    (isQuantumSeedOfTriangulation_iff_isTriangulationSeed.1 h) e
  rw [← h1, not_not]

/-- The exchange matrix of the quantum seed of a triangulation: its entry at an arc `i` and an
exchangeable arc `j` is the entry of the skew-adjacency matrix, the number of triangles in which
`j` follows `i` counterclockwise minus the number of those in which `i` follows `j`. -/
theorem B_apply (h : IsQuantumSeedOfTriangulation o v T φ Sd) (i : Fin N) (j : ex) :
    Sd.B i j = T.skewAdjacency i j :=
  MullerClusterSanity.B_eq_skewAdjacency
    (isQuantumSeedOfTriangulation_iff_isTriangulationSeed.1 h) i j

/-- The compatibility matrix of the quantum seed of a triangulation is the orientation
matrix. -/
theorem Λ_eq (h : IsQuantumSeedOfTriangulation o v T φ Sd) : Sd.Λ = T.orientationMatrix :=
  MullerClusterSanity.Λ_eq_orientationMatrix
    (isQuantumSeedOfTriangulation_iff_isTriangulationSeed.1 h)

/-- Muller's Proposition 7.8 for the quantum seed of a triangulation: the product of the
compatibility matrix with the exchange matrix is four times the inclusion of the exchangeable
indices. -/
theorem Λ_mul_B (h : IsQuantumSeedOfTriangulation o v T φ Sd) :
    Sd.Λ * Sd.B = Matrix.diagonal (fun _ : Fin N => (4 : ℤ)) *
      Matrix.of fun (i : Fin N) (j : ex) => if i = (j : Fin N) then (1 : ℤ) else 0 :=
  MullerClusterSanity.Λ_mul_B_of_isTriangulationSeed
    (isQuantumSeedOfTriangulation_iff_isTriangulationSeed.1 h)

/-- The frame of the quantum seed of a triangulation at a basis vector is the image of every
class of the arc: the seed does not depend on the arcs that represent the edges. -/
theorem M_single (h : IsQuantumSeedOfTriangulation o v T φ Sd) {e : Fin N}
    {x : MullerSkein o ((U : Set S)ᶜ) R (v ^ 2)} (hx : IsEdgeClass o v T e x) :
    Sd.M (Pi.single e 1) = φ x :=
  MullerClusterSanity.M_single_eq_of_isEdgeClass
    (isQuantumSeedOfTriangulation_iff_isTriangulationSeed.1 h) hx

/-- The frame of the quantum seed of a triangulation at an exponent `β` without negative
entries is the image of an element of the skein algebra, the one that Muller's product formula
gives for the monomial of the triangulation with exponent `β`:
`v ^ (-∑ i < j, Λ i j * βᵢ * βⱼ) • (x₀ ^ β₀ * ⋯ * x_{N-1} ^ β_{N-1})` for classes `xᵢ` of the
arcs. -/
theorem M_natCast (h : IsQuantumSeedOfTriangulation o v T φ Sd)
    {x : Fin N → MullerSkein o ((U : Set S)ᶜ) R (v ^ 2)} (hx : ∀ e, IsEdgeClass o v T e (x e))
    (β : Fin N → ℕ) :
    Sd.M (fun i => (β i : ℤ)) =
      φ ((v ^ (-∑ i, ∑ j, if i < j then T.orientationMatrix i j * β i * β j else 0)) •
        (List.ofFn fun i => x i ^ β i).prod) := by
  have hl : (φ ∘ fun i => x i ^ β i) = fun i => φ (x i) ^ β i :=
    funext fun i => map_pow φ (x i) (β i)
  rw [isTriple_M_natCast (h.2.2.2 x hx) β, Units.smul_def, Units.smul_def, map_smul,
    map_list_prod, List.map_ofFn, hl]

/-- The frame of the quantum seed of a triangulation at a difference is Muller's Laurent
monomial: `M (β' - β) = v ^ Λ(β, β') • ((M β)⁻¹ * M β')` for the orientation matrix `Λ`. -/
theorem M_sub (h : IsQuantumSeedOfTriangulation o v T φ Sd) (β β' : Fin N → ℤ) :
    Sd.M (β' - β) = (v ^ (β ⬝ᵥ T.orientationMatrix *ᵥ β')) • ((Sd.M β)⁻¹ * Sd.M β') := by
  rw [← Λ_eq h]
  exact Sd.M_sub_eq β β'

/-- The frame of the quantum seed of a triangulation at the sum of two basis vectors is the
product of the images of classes of the two arcs, renormalised by `v ^ (-Λ i j)`. -/
theorem M_single_add_single (h : IsQuantumSeedOfTriangulation o v T φ Sd) {i j : Fin N}
    {x x' : MullerSkein o ((U : Set S)ᶜ) R (v ^ 2)} (hx : IsEdgeClass o v T i x)
    (hx' : IsEdgeClass o v T j x') :
    Sd.M (Pi.single i 1 + Pi.single j 1) = (v ^ (-T.orientationMatrix i j)) • (φ x * φ x') := by
  have h1 : Sd.form (Pi.single i 1) (Pi.single j 1) = T.orientationMatrix i j := by
    rw [QuantumSeed.form, Λ_eq h]
    simp
  rw [Sd.M_add, h1, M_single h hx, M_single h hx']

/-- A triangulation has at most one quantum seed in a given skew field of fractions of the
skein algebra. -/
theorem eq_of_isQuantumSeedOfTriangulation {Sd' : QuantumSeed v K ex}
    (h : IsQuantumSeedOfTriangulation o v T φ Sd)
    (h' : IsQuantumSeedOfTriangulation o v T φ Sd') : Sd = Sd' :=
  MullerClusterSanity.eq_of_isTriangulationSeed
    (isQuantumSeedOfTriangulation_iff_isTriangulationSeed.1 h)
    (isQuantumSeedOfTriangulation_iff_isTriangulationSeed.1 h')

/-- The link with the Laurent cluster monomials of a triangulation: the toric frame of the
quantum seed of a triangulation takes each exponent `α` to the Laurent cluster monomial
`[Δ ^ α]` of `Skein.MullerSkein.IsLaurentClusterMonomial`, and no other element is that
monomial. -/
theorem isLaurentClusterMonomial_iff (h : IsQuantumSeedOfTriangulation o v T φ Sd)
    (α : Fin N → ℤ) (y : K) : IsLaurentClusterMonomial o v T φ α y ↔ y = Sd.M α :=
  MullerLaurentSanity.isLaurentClusterMonomial_iff_of_isTriangulationSeed
    (isQuantumSeedOfTriangulation_iff_isTriangulationSeed.1 h)

/-- Existence of the quantum seed, from the embedding of the skein algebra in a quantum torus.
Let `T` be a triangulation of a marked surface, over a commutative domain, with orientation
matrix `Λ`, and let `ψ` make the skew field of fractions of the quantum torus of `Λ` a skew field
of fractions of the skein algebra, every class of an arc going to the generator of that arc.
Then `T` has a quantum seed in that skew field, whose frame is the frame of the quantum torus. -/
theorem exists_isQuantumSeedOfTriangulation_of_torus [IsDomain R] (hT : IsTriangulation o T)
    {Λ : Matrix (Fin N) (Fin N) ℤ} (hΛ : Λ = T.orientationMatrix)
    (ψ : MullerSkein o ((U : Set S)ᶜ) R (v ^ 2) →ₐ[R]
      Skein.QuantumTorus.FractionField R v (TorusModel.form Λ))
    (hψ : IsSkewFieldOfFractions ψ.toRingHom)
    (hgen : ∀ e x, IsEdgeClass o v T e x → ψ x = TorusModel.monomial v Λ (Pi.single e 1)) :
    ∃ (ex : Finset (Fin N)) (Sd : QuantumSeed v
        (Skein.QuantumTorus.FractionField R v (TorusModel.form Λ)) ex),
      IsQuantumSeedOfTriangulation o v T ψ Sd ∧
        ∀ e, Sd.M (Pi.single e 1) = TorusModel.monomial v Λ (Pi.single e 1) := by
  obtain ⟨ex, Sd, h, hM⟩ :=
    MullerClusterSanity.exists_isTriangulationSeed_of_torus hT hΛ ψ hψ hgen
  exact ⟨ex, Sd, isQuantumSeedOfTriangulation_iff_isTriangulationSeed.2 h, hM⟩

/-- A non-example: a mutation of the quantum seed of a triangulation is not the quantum seed of
the same triangulation. -/
theorem not_isQuantumSeedOfTriangulation_of_isMutation
    (h : IsQuantumSeedOfTriangulation o v T φ Sd) {Sd' : QuantumSeed v K ex} (i : ex)
    (hm : Sd.IsMutation i Sd') : ¬ IsQuantumSeedOfTriangulation o v T φ Sd' :=
  fun h' => MullerClusterSanity.not_isTriangulationSeed_of_isMutation
    (isQuantumSeedOfTriangulation_iff_isTriangulationSeed.1 h) i hm
    (isQuantumSeedOfTriangulation_iff_isTriangulationSeed.1 h')

/-- A non-example: a triangulation that has a quantum seed has none as a triangulation of the
marked surface with the reversed orientation, in any skew field of fractions of the skein
algebra of the reversed surface. -/
theorem not_isQuantumSeedOfTriangulation_neg (h : IsQuantumSeedOfTriangulation o v T φ Sd)
    {K' : Type*} [DivisionRing K'] [Algebra R K']
    (φ' : MullerSkein (-o) ((U : Set S)ᶜ) R (v ^ 2) →ₐ[R] K') {ex' : Finset (Fin N)}
    (Sd' : QuantumSeed v K' ex') : ¬ IsQuantumSeedOfTriangulation (-o) v T φ' Sd' :=
  fun h' => MullerClusterSanity.not_isTriangulationSeed_neg
    (isQuantumSeedOfTriangulation_iff_isTriangulationSeed.1 h) φ' Sd'
    (isQuantumSeedOfTriangulation_iff_isTriangulationSeed.1 h')

end

/-! ### The empty surface and the half-plane -/

section

open scoped Manifold ContDiff

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [IsEmpty S] {F : Type*} [Fintype F] {N : ℕ} {k : Type*} [Field k]
  (o : Manifold.Orientation (𝓡∂ 2) S) (v : kˣ) {U : TopologicalSpace.Opens S}
  (T : IdealTriangulation U F (Fin N))

/-- A non-example: the empty surface has a skew field of fractions of its skein algebra, over a
field, but no quantum seed is the quantum seed of a triangulation of it, not even the seed
without indices: the quantum seed of a triangulation belongs to a triangulated marked
surface. -/
theorem exists_isSkewFieldOfFractions_not_isQuantumSeedOfTriangulation_of_isEmpty :
    ∃ φ : MullerSkein o ((U : Set S)ᶜ) k (v ^ 2) →ₐ[k] k,
      IsSkewFieldOfFractions φ.toRingHom ∧
        ∀ (ex : Finset (Fin N)) (Sd : QuantumSeed v k ex),
          ¬ IsQuantumSeedOfTriangulation o v T φ Sd := by
  obtain ⟨φ, hφ, h⟩ :=
    MullerClusterSanity.exists_isSkewFieldOfFractions_not_isTriangulationSeed_of_isEmpty o v T
  exact ⟨φ, hφ, fun ex Sd h' =>
    h ex Sd (isQuantumSeedOfTriangulation_iff_isTriangulationSeed.1 h')⟩

end

section

open scoped Manifold ContDiff

open Skein.MarkedHalfPlane

variable {R : Type*} [CommRing R] {K : Type*} [DivisionRing K] [Algebra R K] (v : Rˣ)
  (o : Manifold.Orientation (𝓡∂ 2) (EuclideanHalfSpace 2))
  (φ : MullerSkein o ((opens : Set (EuclideanHalfSpace 2))ᶜ) R (v ^ 2) →ₐ[R] K)

/-- A non-example: the triangle that fills the half-plane with two marked points has no quantum
seed: its edge `1` runs to infinity and is no arc of the marked surface. -/
theorem not_isQuantumSeedOfTriangulation_halfPlane {ex : Finset (Fin 3)}
    (Sd : QuantumSeed v K ex) : ¬ IsQuantumSeedOfTriangulation o v triangulation φ Sd :=
  fun h => MullerClusterSanity.not_isTriangulationSeed_halfPlane v o φ Sd
    (isQuantumSeedOfTriangulation_iff_isTriangulationSeed.1 h)

end

/-! ### The disc with three marked points -/

section

open scoped Manifold ContDiff

open Manifold Surface.MarkedDisc Skein.MarkedDisc

variable {R : Type*} [CommRing R] {K : Type*} [DivisionRing K] [Algebra R K] (v : Rˣ)
  (φ : MullerSkein (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ) R (v ^ 2) →ₐ[R] K)

/-- The quantum seed of the disc with three marked points cut into one ideal triangle, with no
hypothesis on the classes of the edges: a seed is the quantum seed of the triangulated disc
exactly when the map makes `K` a skew field of fractions of the skein algebra and the seed is
the triple that the triangle prescribes with the images of the classes of the three chords. -/
theorem isQuantumSeedOfTriangulation_disc_iff {ex : Finset (Fin 3)} (Sd : QuantumSeed v K ex) :
    IsQuantumSeedOfTriangulation (ClosedBall.orientation 2) v triangulation φ Sd ↔
      IsSkewFieldOfFractions φ.toRingHom ∧
        IsTriple Sd triangulation fun k =>
          φ (mk (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ) R (v ^ 2)
            (arcTangleOpens k)) := by
  rw [isQuantumSeedOfTriangulation_iff_isTriangulationSeed,
    MullerClusterSanity.isTriangulationSeed_disc_iff, isTriple_iff_isSeedOf]

/-- The quantum seed of the triangulated disc with three marked points has no exchangeable
index: the three chords are boundary arcs. -/
theorem ex_eq_empty_of_isQuantumSeedOfTriangulation_disc {ex : Finset (Fin 3)}
    {Sd : QuantumSeed v K ex}
    (h : IsQuantumSeedOfTriangulation (ClosedBall.orientation 2) v triangulation φ Sd) :
    ex = ∅ :=
  MullerClusterSanity.ex_eq_empty_of_isTriangulationSeed_disc v φ
    (isQuantumSeedOfTriangulation_iff_isTriangulationSeed.1 h)

/-- The sign of the compatibility matrix against the product of the skein algebra, on the disc
with three marked points.  With no hypothesis, the classes of the chords `0` and `1` satisfy
`x₀ * x₁ = q⁻¹ • (x₁ * x₀)` in the skein algebra, for `q = v ^ 2`.  In the quantum seed of the
triangulated disc the compatibility matrix has the entry `-1` at `0, 1`, and the cluster
variables of the two chords quasi-commute as their classes do, with the exponent
`2 * Λ 0 1 = -2` of `v`. -/
theorem arc_product_disc_and_Λ_zero_one {ex : Finset (Fin 3)} (Sd : QuantumSeed v K ex) :
    mk (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ) R (v ^ 2) (arcTangleOpens 0) *
          mk (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ) R (v ^ 2)
            (arcTangleOpens 1) =
        (v ^ (-2 : ℤ)) •
          (mk (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ) R (v ^ 2)
              (arcTangleOpens 1) *
            mk (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ) R (v ^ 2)
              (arcTangleOpens 0)) ∧
      (IsQuantumSeedOfTriangulation (ClosedBall.orientation 2) v triangulation φ Sd →
        Sd.Λ 0 1 = -1 ∧
          Sd.M (Pi.single 0 1) * Sd.M (Pi.single 1 1) =
            (v ^ (-2 : ℤ)) • (Sd.M (Pi.single 1 1) * Sd.M (Pi.single 0 1))) := by
  refine ⟨MullerClusterSanity.arc_zero_mul_arc_one_disc v, fun h => ⟨?_, ?_⟩⟩
  · exact (MullerClusterSanity.arc_zero_mul_arc_one_disc_and_Λ_zero_one v φ Sd).2
      (isQuantumSeedOfTriangulation_iff_isTriangulationSeed.1 h)
  · rw [M_single h (MullerSkeinSanity.isEdgeClass_arc v 0),
      M_single h (MullerSkeinSanity.isEdgeClass_arc v 1), ← map_mul, ← map_mul,
      MullerClusterSanity.arc_zero_mul_arc_one_disc v, Units.smul_def, Units.smul_def, map_smul]

end

/-! ### The disc with four marked points -/

section

open scoped Manifold ContDiff

open Manifold Surface.MarkedSquare

variable {R : Type*} [CommRing R] {K : Type*} [DivisionRing K] [Algebra R K] (v : Rˣ)
  (φ : MullerSkein (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ) R (v ^ 2) →ₐ[R] K)

/-- The quantum seed of the disc with four marked points cut by a diameter, with no hypothesis
on the classes of the edges: a seed is the quantum seed of the triangulation exactly when the
map makes `K` a skew field of fractions of the skein algebra and the seed is the triple that
the two triangles prescribe with the images of the classes of the five arcs. -/
theorem isQuantumSeedOfTriangulation_square_iff {ex : Finset (Fin 5)}
    (Sd : QuantumSeed v K ex) :
    IsQuantumSeedOfTriangulation (ClosedBall.orientation 2) v triangulation φ Sd ↔
      IsSkewFieldOfFractions φ.toRingHom ∧
        IsTriple Sd triangulation fun e =>
          φ (mk (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ) R (v ^ 2)
            (Skein.MarkedSquare.arcTangleOpens e)) := by
  rw [isQuantumSeedOfTriangulation_iff_isTriangulationSeed,
    MullerClusterSanity.isTriangulationSeed_square_iff, isTriple_iff_isSeedOf]

/-- A quantum seed of the triangulated disc with four marked points, if there is one, has the
diameter as its only exchangeable index, and its exchange matrix has the single column
`0, -1, 1, -1, 1`: the diameter is exchanged against the four boundary arcs, with alternating
signs around the circle. -/
theorem ex_B_of_isQuantumSeedOfTriangulation_square {ex : Finset (Fin 5)}
    {Sd : QuantumSeed v K ex}
    (h : IsQuantumSeedOfTriangulation (ClosedBall.orientation 2) v triangulation φ Sd) :
    ex = {0} ∧ ∀ j : ex, (fun i => Sd.B i j) = ![0, -1, 1, -1, 1] :=
  MullerClusterSanity.ex_B_of_isTriangulationSeed_square v φ
    (isQuantumSeedOfTriangulation_iff_isTriangulationSeed.1 h)

/-- In a quantum seed of the triangulated disc with four marked points, the frame at the vector
of the boundary arcs `1` and `4`, which meet at a marked point, is `v⁻¹` times the product of
the images of the classes of the two chords. -/
theorem M_one_four_of_isQuantumSeedOfTriangulation_square {ex : Finset (Fin 5)}
    {Sd : QuantumSeed v K ex}
    (h : IsQuantumSeedOfTriangulation (ClosedBall.orientation 2) v triangulation φ Sd) :
    Sd.M (Pi.single 1 1 + Pi.single 4 1) = (v ^ (-1 : ℤ)) •
      (φ (mk (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ) R (v ^ 2)
          (Skein.MarkedSquare.arcTangleOpens 1)) *
        φ (mk (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ) R (v ^ 2)
          (Skein.MarkedSquare.arcTangleOpens 4))) := by
  have h1 := M_single_add_single h (MullerSkeinSanity.isEdgeClass_square v 1)
    (MullerSkeinSanity.isEdgeClass_square v 4)
  have h2 : triangulation.orientationMatrix = SquareSeed.Λ := SquareSeed.orientationMatrix_side
  have h3 : SquareSeed.Λ 1 4 = 1 := by decide
  rw [h2, h3] at h1
  exact h1

end

end Skein.SeedOfTriangulationSanity
