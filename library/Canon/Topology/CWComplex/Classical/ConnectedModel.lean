import Canon.AlgebraicTopology.HomologyTheory.Reduced
import Canon.Topology.CWComplex.Classical.CellularApproximation

universe u v

noncomputable section

open Set Function Topology

namespace Topology

/-- A space `X` is *aspherical* if `πₙ(X, x) = 0` for all `n ≥ 2` and every basepoint `x ∈ X`.
There is no connectedness requirement: every discrete space is aspherical, and so is the empty
space.
Original citation: Hatcher, Algebraic Topology, §4.1.
See more: Alexander–Kapovitch–Petrunin, Invitation to Alexandrov geometry: CAT[0] spaces,
arXiv:1701.03483.
Catalogue: ht-def-aspherical-space-2. -/
def IsAspherical (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ (x : X) (n : ℕ), 2 ≤ n → Subsingleton (π_ n X x)

/-- A *based CW complex* `(K, k₀)`: a CW complex `K` with a single vertex, which is the basepoint
`k₀`, and based attaching maps. Each `(n+1)`-cell's characteristic map sends the basepoint
`(1, 0, …, 0)` of `Sⁿ = ∂Dⁿ⁺¹` to `k₀`. A based CW complex is path-connected. May–Ponto use it for
finite `K` as the source of the function space `F(K, X)`, after rearranging `K` up to homotopy.
Original citation: May, Ponto, More Concise Algebraic Topology, §6.3.
See more: May, Hopf algebra notes; May, A primer on spectral sequences.
Catalogue: ht-def-based-cw-complex. -/
def IsBasedCWComplex (K : Type u) [TopologicalSpace K] [CWSpace K] (k₀ : K) : Prop :=
  (∃ i : RelCWComplex.cell (univ : Set K) 0, (∀ j, j = i) ∧ RelCWComplex.map 0 i 0 = k₀) ∧
    ∀ (n : ℕ) (i : RelCWComplex.cell (univ : Set K) (n + 1)),
      RelCWComplex.map (n + 1) i (Pi.single 0 1) = k₀

/-- `B` is obtained from `A` by *attaching `k`-cells to improve `f : A → X`*, with extension
`g : B → X`. The map `ι : A → B` is an embedding. `(B, ι(A))` has a relative CW structure
whose cells all have dimension `k`. `g ∘ ι = f`. For every basepoint `a ∈ A`,
`g_* : πᵢ(B, ι a) → πᵢ(X, f a)` is surjective for `i = k` and, when `k > 0`, injective for
`i = k - 1`. For `i = 0` these say that `g` meets every path component of `X`, and that `g`
separates the path components of `B`.
Hatcher builds such a `B` in two steps. First, `k`-cells are attached along representatives of the
kernels on `πₖ₋₁`. Second, `k`-spheres are wedged on at each `a_γ` for the generators of `πₖ(X)`.
Original citation: Hatcher, Algebraic Topology, §4.1.
See more: Ranicki, Algebraic and Geometric Surgery, Definition 3.29 (the induction step).
Catalogue: ht-con-attaching-cells-to-a-map-to-improve-its-effect-on-homotopy-g. -/
def IsImprovingCellAttachment (k : ℕ) {A X B : Type u} [TopologicalSpace A] [TopologicalSpace X]
    [TopologicalSpace B] (f : C(A, X)) (ι : C(A, B)) (g : C(B, X)) : Prop :=
  IsEmbedding ι ∧ T2Space B ∧ g.comp ι = f ∧
    (∃ h : RelCWComplex (univ : Set B) (range ι),
      ∀ m, m ≠ k → IsEmpty (@RelCWComplex.cell B _ univ _ h m)) ∧
    (k = 0 → A → ∀ x : X, ∃ b, Joined (g b) x) ∧
    (∀ (a : A) (i : ℕ), i + 1 = k → Surjective (HomotopyGroup.mapHom g (x₀ := ι a) rfl i)) ∧
    (k = 1 → A → ∀ b b' : B, Joined (g b) (g b') → Joined b b') ∧
    ∀ (a : A) (i : ℕ), i + 2 = k → Injective (HomotopyGroup.mapHom g (x₀ := ι a) rfl i)

/-- An *`n`-connected CW model* of a pair `(X, A)`, `A ≠ ∅`, consists of a Hausdorff space `Z`, an
embedding `ι : A → Z` and a map `f : Z → X`, such that:
* `(Z, ι(A))` has a relative CW structure and is an `n`-connected pair;
* `f ∘ ι` is the inclusion `A ⊆ X`;
* for every `z ∈ Z`, `f_* : πᵢ(Z, z) → πᵢ(X, f z)` is bijective for `i > n` and injective for
  `i = n`. For `i = 0` injectivity means that `f` separates path components.
Then `πₙ(A) → πₙ(Z) → πₙ(X)` factors `πₙ(A) → πₙ(X)` as a surjection followed by an injection.
The general map `f : A → X` is reduced to this case by its mapping cylinder.
Original citation: Hatcher, Algebraic Topology, §4.1.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467.
Catalogue: ht-def-n-connected-cw-model. -/
def IsNConnectedCWModel (n : ℕ) {X : Type u} [TopologicalSpace X] (A : Set X) {Z : Type u}
    [TopologicalSpace Z] (ι : C(A, Z)) (f : C(Z, X)) : Prop :=
  IsEmbedding ι ∧ T2Space Z ∧ Nonempty (RelCWComplex (univ : Set Z) (range ι)) ∧ A.Nonempty ∧
    IsNConnectedPair n (range ι) ∧ (∀ a : A, f (ι a) = a) ∧
    (∀ (z : Z) (i : ℕ), n ≤ i → Bijective (HomotopyGroup.mapHom f (x₀ := z) rfl i)) ∧
    (n = 0 → ∀ z z' : Z, Joined (f z) (f z') → Joined z z') ∧
    ∀ (z : Z) (i : ℕ), i + 1 = n → Injective (HomotopyGroup.mapHom f (x₀ := z) rfl i)

end Topology

namespace Pi

/-- The *weak product* `∏ʷᵢ Yᵢ` of based spaces `(Yᵢ, yᵢ)`: the points of `∏ᵢ Yᵢ` whose coordinates
are all basepoints except for finitely many. As a space it has the subspace topology of the product
topology. For a finite index set it is the whole product.
See more: May, A Concise Course in Algebraic Topology, §1, unnumbered Definition (p. 176).
Catalogue: ht-def-weak-product. -/
def weakProduct {ι : Type u} {Y : ι → Type v} (y : ∀ i, Y i) : Set (∀ i, Y i) :=
  {p | {i | p i ≠ y i}.Finite}

end Pi
