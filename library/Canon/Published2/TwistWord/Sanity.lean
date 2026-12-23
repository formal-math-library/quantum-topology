/-
Tests for the linking matrix of a word of Dehn twists.
-/
import Canon.Published2.TwistWord
import Canon.Published2.LayeredLink.Sanity
import Canon.Published2.SeifertPairing
import Canon.LinearAlgebra.Matrix.Inertia
import Canon.Lemmas.NegativeDefiniteFilling.Lattice.Signature
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-!
# Tests for the linking matrix of a word of Dehn twists

* The linking matrix is symmetric.
* For curves on a Seifert surface the entry above the diagonal is the linking number of the lower
  curve with the upper one pushed off the surface, and for the layered link of a word of signed
  bands it is the linking number of the two components. For one letter in the plane the diagonal
  entry is the self-linking number of the layered link.
* On the unknotted torus with one hole, the longitude followed by the meridian has the linking
  matrix of an unlink with framings `-1`; the opposite order gives a singular matrix, that of a
  surgery with infinite first homology.
* On the fibre surface of the trefoil knot, the word `a b a b a b a b` of right-handed twists about
  two curves that meet once has an even unimodular linking matrix with signature `-8`: the surgery
  is the Poincaré sphere, with Rokhlin invariant `1`.
-/

namespace Published2.TwistWordSanity

open TwistWord Matrix
open scoped Manifold ContDiff Topology

variable {n : ℕ}

/-- The linking matrix is symmetric. -/
theorem isSymm_linkingMatrix {A : Type*} [AddCommGroup A] (V : LinearMap.BilinForm ℤ A)
    (w : Fin n → A × ℤˣ) : (linkingMatrix V w).IsSymm := by
  ext i j
  simp only [linkingMatrix, transpose_apply, of_apply, min_comm j i, max_comm j i, eq_comm (a := j)]
  rcases eq_or_ne i j with rfl | h
  · rfl
  · simp [h]

open Knot in
/-- Above the diagonal the linking matrix has the linking numbers of the lower curve with the upper
curve pushed off the surface. -/
theorem eventually_linkingMatrix_eq {m : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    {F : Set (EuclideanSpace ℝ (Fin 3))} {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x₀ : F} {V : LinearMap.BilinForm ℤ (Additive (Abelianization (FundamentalGroup F x₀)))}
    (h : IsSeifertPairing L F ν V) (a : Fin n → C(Circle, F)) (g : Fin n → FundamentalGroup F x₀)
    (ha : ∀ i, ContDiff ℝ ∞ fun t : ℝ => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
    (hg : ∀ i, FundamentalGroup.RepresentsLoop (g i) (a i)) (ε : Fin n → ℤˣ) {i j : Fin n}
    (hij : i < j) : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      linkingMatrix V (fun i => (Additive.ofMul (Abelianization.of (g i)), ε i)) i j =
        curveLinkingNumber (fun t => a i (Circle.exp t))
          (IsSeifertMatrix.pushOff ν δ fun t => a j (Circle.exp t)) := by
  simpa [linkingMatrix, hij.le, hij.ne] using h.apply_eq _ _ _ _ (ha i) (ha j) (hg i) (hg j)

/-- Above the diagonal the linking matrix has the linking numbers of the layered link, if `V` takes
as its values the linking numbers of curves at the levels `0` and `1`. -/
theorem linkingNumber_layeredLink {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
    [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S] {c : S × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hc : Manifold.IsSmoothEmbedding (I.prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ c)
    (w : Fin n → DehnTwist.SignedBand I S) {A : Type*} [AddCommGroup A]
    {V : LinearMap.BilinForm ℤ A} {x : Fin n → A}
    (hV : ∀ i j, V (x i) (x j) = Knot.curveLinkingNumber
      (fun t => c ((w i).core (Circle.exp t), 0)) fun t => c ((w j).core (Circle.exp t), 1))
    {i j : Fin n} (hij : i < j) : (layeredLink c hc w).toLink.linkingNumber i j =
      linkingMatrix V (fun i => (x i, (w i).sign)) i j := by
  simp [LayeredLinkSanity.linkingNumber_layeredLink_eq hc w hij, linkingMatrix, hij.le, hij.ne, hV]

open PlaneCollar in
/-- For one letter in the plane, in which all curves are null-homologous, the linking matrix has the
self-linking number of the layered link as its entry. -/
theorem isSelfLinkingNumber_linkingMatrix (ε : ℤˣ) :
    (layeredLink collar isSmoothEmbedding_collar
      fun _ : Fin 1 => LayeredLinkSanity.letter ε).IsSelfLinkingNumber
        (linkingMatrix 0 (fun _ : Fin 1 => ((0 : ℤ), ε)) 0 0) := by
  simpa [linkingMatrix] using LayeredLinkSanity.isSelfLinkingNumber_layeredLink ε

/-- The linking matrix of a word of twists about curves of a basis, in which the Seifert pairing has
the matrix `S`. -/
theorem linkingMatrix_single {m : ℕ} (S : Matrix (Fin m) (Fin m) ℤ) (p : Fin n → Fin m)
    (ε : Fin n → ℤˣ) : linkingMatrix (toBilin' S) (fun i => (Pi.single (p i) 1, ε i)) =
      of fun i j => S (p (min i j)) (p (max i j)) - if i = j then (ε i : ℤ) else 0 := by
  ext i j
  simp [linkingMatrix, toBilin'_single]

/-- On the unknotted torus with one hole the meridian links the longitude pushed off once, and the
longitude does not link the meridian pushed off. For the longitude below the meridian the link is an
unlink. -/
theorem linkingMatrix_torus :
    linkingMatrix (toBilin' !![0, 0; -1, 0]) (fun i : Fin 2 => (Pi.single (![0, 1] i) 1, 1)) =
      !![-1, 0; 0, -1] := by
  rw [linkingMatrix_single]
  decide

/-- With the meridian below the longitude the linking matrix is singular. -/
theorem linkingMatrix_torus_swap :
    linkingMatrix (toBilin' !![0, 0; -1, 0]) (fun i : Fin 2 => (Pi.single (![1, 0] i) 1, 1)) =
      !![-1, -1; -1, -1] := by
  rw [linkingMatrix_single]
  decide

/-! ### The trefoil knot -/

/-- The linking matrix of the word `a b a b a b a b` on the fibre surface of the trefoil knot. -/
theorem linkingMatrix_trefoil :
    linkingMatrix (toBilin' !![-1, 1; 0, -1])
        (fun i : Fin 8 => (Pi.single (![0, 1, 0, 1, 0, 1, 0, 1] i) 1, 1)) =
      !![-2, 1, -1, 1, -1, 1, -1, 1; 1, -2, 0, -1, 0, -1, 0, -1; -1, 0, -2, 1, -1, 1, -1, 1;
        1, -1, 1, -2, 0, -1, 0, -1; -1, 0, -1, 0, -2, 1, -1, 1; 1, -1, 1, -1, 1, -2, 0, -1;
        -1, 0, -1, 0, -1, 0, -2, 1; 1, -1, 1, -1, 1, -1, 1, -2] := by
  rw [linkingMatrix_single]
  decide

/-- **The Poincaré sphere.** The linking matrix of the word `a b a b a b a b` on the fibre surface
of the trefoil knot is invertible over the integers, has even diagonal entries and has the signature
`-8`. -/
theorem unimodular_even_signature_trefoil {M : Matrix (Fin 8) (Fin 8) ℤ}
    (hM : M = linkingMatrix (toBilin' !![-1, 1; 0, -1])
      (fun i : Fin 8 => (Pi.single (![0, 1, 0, 1, 0, 1, 0, 1] i) 1, 1))) :
    IsUnit M ∧ (∀ i, Even (M i i)) ∧ (M.map (Int.cast : ℤ → ℝ)).signature = -8 := by
  rw [linkingMatrix_trefoil] at hM
  let N : Matrix (Fin 8) (Fin 8) ℤ :=
    !![-2, -1, 0, -1, 1, 0, 1, 1; -1, -2, 1, 0, 1, 1, 0, 1; 0, 1, -2, -1, 0, -1, 1, 0;
      -1, 0, -1, -2, 1, 0, 1, 1; 1, 1, 0, 1, -2, -1, 0, -1; 0, 1, -1, 0, -1, -2, 1, 0;
      1, 0, 1, 1, 0, 1, -2, -1; 1, 1, 0, 1, -1, 0, -1, -2]
  let R : Matrix (Fin 8) (Fin 8) ℤ :=
    !![2, -2, 2, -2, 1, -2, 1, -2; 2, 0, 0, 0, 1, 0, 1, 0; 0, 2, 2, 0, 1, 0, 1, 0;
      0, 0, 0, 2, 1, 0, 1, 0; 0, 0, 0, 0, 1, -2, -1, 0; 0, 0, 0, 0, 1, 0, 1, -2;
      0, 0, 0, 0, 1, 0, 1, 0; 0, 0, 0, 0, 1, 0, -1, 0]
  have h1 : N * M = 1 := by
    rw [hM]
    decide +kernel
  have h2 : Rᵀ * R = (-4 : ℤ) • M := by
    rw [hM]
    decide +kernel
  refine ⟨IsUnit.of_mul_eq_one_right _ h1, by rw [hM]; decide, ?_⟩
  let f : ℤ →+* ℝ := Int.castRingHom ℝ
  have h3 : (R.map f)ᵀ * R.map f = (-4 : ℝ) • M.map f := by
    rw [← transpose_map, ← Matrix.map_mul, h2]
    ext i j
    rw [map_apply, Matrix.smul_apply, Matrix.smul_apply, map_apply, smul_eq_mul, smul_eq_mul,
      map_mul]
    norm_num
  have h1' : N.map f * M.map f = 1 := by
    rw [← Matrix.map_mul, h1, Matrix.map_one _ f.map_zero f.map_one]
  have h4 : Function.Injective (R.map f).mulVec := fun x y h => by
    have h5 := congrArg (N.map f *ᵥ ·) (congrArg ((R.map f)ᵀ *ᵥ ·) h)
    simp only [mulVec_mulVec, h3, smul_mulVec] at h5
    simp only [mulVec_smul, mulVec_mulVec, h1', one_mulVec] at h5
    exact smul_right_injective _ (by norm_num : (-4 : ℝ) ≠ 0) h5
  have h5 : (-(M.map f)).PosDef := by
    have h6 := (PosDef.conjTranspose_mul_self _ h4).smul (show (0 : ℝ) < 1 / 4 by norm_num)
    rw [conjTranspose_eq_transpose_of_trivial, h3, smul_smul] at h6
    norm_num at h6
    exact h6
  exact signature_of_negDef h5

end Published2.TwistWordSanity
