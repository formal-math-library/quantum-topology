import Canon.KnotContact.Augmentation.Sanity
import Canon.Published3.KnotContact.Augmentation

/-!
# Tests of augmentations and of the matrices of the knot DGA

* An augmentation of a semifree algebra may be tested on the generators. One of the framed knot DGA
  is the same as a map from the algebra of cords that satisfies two equations between matrices.
* The unknot and the trefoil have augmentations at the zeros of a polynomial, and over the complex
  numbers the points with an augmentation form the augmentation variety. An algebra in which `1` is
  a boundary has none.
* The matrices `A`, `Â` and `Λ` on one and on two strands, and the identity `φ(A) = Φ^L A Φ^R`.
* The inclusion of cords is injective and not surjective, and it gives the matrices `Φ^L` and `Φ^R`
  as coefficients of the action on the cords that end on the added strand.
-/

namespace Published3.KnotContact

open _root_.KnotContact FreeAlgebra

variable {R : Type*} [CommRing R]

section Semifree

variable {X S : Type*} [Ring S] [Algebra R S]

/-- A map of algebras that vanishes on the generators of nonzero degree vanishes in all nonzero
degrees. -/
private theorem map_of_mem_homog {M : Type*} [AddCommMonoid M] {deg : X → M}
    {ε : FreeAlgebra R X →ₐ[R] S} (h : ∀ x, deg x ≠ 0 → ε (ι R x) = 0) {k : M} (hk : k ≠ 0)
    {p : FreeAlgebra R X} (hp : p ∈ NgDGA.homog R deg k) : ε p = 0 := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨w, rfl, rfl⟩ := hp
    obtain ⟨x, hx, hx0⟩ : ∃ x ∈ w, deg x ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hk (List.sum_eq_zero fun y hy => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
        exact hc x hx)
    rw [map_list_prod]
    exact List.prod_eq_zero (List.mem_map.2 ⟨_, List.mem_map_of_mem hx, h x hx0⟩)
  | zero => exact map_zero ε
  | add p q _ _ hp hq => rw [map_add, hp, hq, add_zero]
  | smul r p _ hp => rw [map_smul, hp, smul_zero]

/-- For a free algebra on graded generators both conditions may be tested on the generators. -/
theorem isAugmentation_iff_generators (deg : X → ℕ) (d : X → FreeAlgebra R X)
    (ε : FreeAlgebra R X →ₐ[R] S) :
    IsAugmentation (NgDGA.homog R deg) (NgDGA.signedDer deg d) ε ↔
      (∀ x, deg x ≠ 0 → ε (ι R x) = 0) ∧ ∀ x, ε (d x) = 0 := by
  refine ⟨fun h => ⟨fun x hx => h.map_of_ne_zero _ hx _ (NgDGA.ι_mem_homog deg x), fun x => ?_⟩,
    fun h => ⟨fun k hk p hp => map_of_mem_homog h.1 hk hp, fun p => ?_⟩⟩
  · rw [← NgDGA.signedDer_ι deg d]
    exact h.map_differential _
  · induction p using FreeAlgebra.induction with
    | grade0 r => rw [NgDGA.signedDer_algebraMap, map_zero]
    | grade1 x => rw [NgDGA.signedDer_ι, h.2]
    | mul p q hp hq => rw [NgDGA.signedDer_mul, map_add, map_mul, map_mul, hp, hq, mul_zero, zero_mul,
        add_zero]
    | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]

/-- Without differential and with all generators in nonzero degrees there is exactly one
augmentation. -/
theorem existsUnique_isAugmentation (deg : X → ℕ) (h : ∀ x, deg x ≠ 0) :
    ∃! ε : FreeAlgebra R X →ₐ[R] S, IsAugmentation (NgDGA.homog R deg) 0 ε :=
  ⟨FreeAlgebra.lift R 0, ⟨fun _ hk _ hp => map_of_mem_homog (fun x _ => by simp) hk hp, by simp⟩,
    fun ε hε => FreeAlgebra.hom_ext <| funext fun x => by
      simpa using hε.map_of_ne_zero _ (h x) _ (NgDGA.ι_mem_homog deg x)⟩

/-- If `1` is a boundary, there is no augmentation. -/
theorem not_hasAugmentation_of_differential_eq_one {M A : Type*} [Nontrivial R] [Zero M] [Ring A]
    [Algebra R A] (𝒜 : M → Submodule R A) (d : A →ₗ[R] A) {b : A} (hb : d b = 1) :
    ¬ HasAugmentation 𝒜 d := fun ⟨ε, h⟩ => by
  have h1 := h.map_differential b
  rw [hb, map_one] at h1
  exact one_ne_zero h1

end Semifree

section KnotDGA

variable {n : ℕ} (lam μ U V : Rˣ) (w : List (Fin (n - 1) × Bool))

/-- A map of algebras on a matrix of weighted cords. -/
private theorem map_triangleMatrix {S T : Type*} [Ring S] [Algebra R S] [Ring T] [Algebra R T]
    (f : S →ₐ[R] T) (x y z : R) (v : {p : Fin n × Fin n // p.1 ≠ p.2} → S) :
    (triangleMatrix x y z v).map f = triangleMatrix x y z fun p => f (v p) := by
  ext i j
  by_cases h : i = j
  · simp [triangleMatrix, h]
  · simp [triangleMatrix, h, apply_ite f]

/-- An augmentation of the framed knot DGA is a map of algebras that vanishes on the generators of
nonzero degree and whose restriction `χ` to the cords satisfies `χ(Â) = Λ χ(Φ^L) χ(A)` and
`χ(A) = χ(Â) χ(Φ^R) Λ⁻¹`. -/
theorem isAugmentation_differential_iff {S : Type*} [Ring S] [Algebra R S]
    (ε : FreeAlgebra R (Generator (Fin n)) →ₐ[R] S) :
    IsAugmentation (NgDGA.homog R Generator.degree) (differential n lam μ U V w) ε ↔
      (∀ g : Generator (Fin n), g.degree ≠ 0 → ε (ι R g) = 0) ∧
        (hatCordMatrix n (μ : R) U).map (ε.comp ofCord) =
          (longitudeMatrix n lam μ U V w).map (algebraMap R S) *
            (leftMatrix R n w).map (ε.comp ofCord) * (cordMatrix n (μ : R) V).map (ε.comp ofCord) ∧
        (cordMatrix n (μ : R) V).map (ε.comp ofCord) =
          (hatCordMatrix n (μ : R) U).map (ε.comp ofCord) *
            (rightMatrix R n w).map (ε.comp ofCord) *
              ((longitudeMatrix n lam μ U V w)⁻¹).map (algebraMap R S) := by
  have hcord (x y z : R) : (triangleMatrix x y z (ι R)).map (ε.comp ofCord) =
      (triangleMatrix x y z fun p : {p : Fin n × Fin n // p.1 ≠ p.2} =>
        ι R (Generator.a p)).map ε := by
    rw [map_triangleMatrix, map_triangleMatrix]
    simp [ofCord]
  have hL : (longitudeMatrix n lam μ U V w).map (algebraMap R S) =
      (Matrix.diagonal fun i => algebraMap R (FreeAlgebra R (Generator (Fin n)))
        (longitudeDiagonal n lam μ U V w i : R)).map ε := by
    rw [longitudeMatrix, Matrix.diagonal_map (map_zero _), Matrix.diagonal_map (map_zero _)]
    simp
  have hL' : ((longitudeMatrix n lam μ U V w)⁻¹).map (algebraMap R S) =
      (Matrix.diagonal fun i => algebraMap R (FreeAlgebra R (Generator (Fin n)))
        (((longitudeDiagonal n lam μ U V w i)⁻¹ : Rˣ) : R)).map ε := by
    have h : (longitudeMatrix n lam μ U V w)⁻¹ =
        Matrix.diagonal fun i => (((longitudeDiagonal n lam μ U V w i)⁻¹ : Rˣ) : R) :=
      Matrix.inv_eq_left_inv (by simp [longitudeMatrix])
    rw [h, Matrix.diagonal_map (map_zero _), Matrix.diagonal_map (map_zero _)]
    simp
  have hcomp (M : Matrix (Fin n) (Fin n) (CordAlgebra R (Fin n))) :
      M.map (ε.comp ofCord) = (M.map ofCord).map ε := by
    rw [Matrix.map_map]; rfl
  rw [cordMatrix, hatCordMatrix, hcord, hcord, hcomp, hcomp, hL, hL', ← Matrix.map_mul,
    ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul, differential,
    isAugmentation_iff_generators]
  refine and_congr_right fun h0 => ⟨fun h => ⟨?_, ?_⟩, fun ⟨hc, hd⟩ => ?_⟩
  · ext i j
    simpa [differentialGen, sub_eq_zero] using h (.c i j)
  · ext i j
    simpa [differentialGen, sub_eq_zero, Matrix.mul_assoc] using h (.d i j)
  · have hc' (i j) : ε (differentialGen n lam μ U V w (.c i j)) = 0 := by
      simpa [differentialGen, sub_eq_zero] using congrFun (congrFun hc i) j
    have hd' (i j) : ε (differentialGen n lam μ U V w (.d i j)) = 0 := by
      simpa [differentialGen, sub_eq_zero, Matrix.mul_assoc] using congrFun (congrFun hd i) j
    have hpos (g : Generator (Fin n)) (hg : g.degree - 1 ≠ 0) :
        ε (differentialGen n lam μ U V w g) = 0 := by
      have h := map_of_mem_homog h0 hg (differential_lowers lam μ U V w g)
      rwa [differential, NgDGA.signedDer_ι] at h
    rintro (p | p | ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩)
    · simp [differentialGen]
    · simpa [differential] using map_differential_b lam μ U V w ε
        (fun i j => by simpa [differential] using hc' i j)
        (fun i j => by simpa [differential] using hd' i j) p
    · exact hc' i j
    · exact hd' i j
    · exact hpos _ (by simp [Generator.degree])
    · exact hpos _ (by simp [Generator.degree])

/-- The unknot: its framed DGA has an augmentation exactly when `U - λ - μ + λ μ V = 0`. -/
theorem hasAugmentation_unknot :
    HasAugmentation (NgDGA.homog R Generator.degree) (differential 1 lam μ U V []) ↔
      (U - lam - μ + lam * μ * V : R) = 0 := by
  obtain ⟨hc, hd, -, -⟩ := differential_unknot lam μ U V
  constructor
  · rintro ⟨ε, h⟩
    have h0 := h.map_differential (ι R (.c 0 0))
    rw [hc, AlgHom.commutes, Algebra.algebraMap_self_apply] at h0
    linear_combination h0
  · intro h
    rw [differential, NgDGA.signedDer_ι] at hc hd
    have hlam : (lam : R) * (lam⁻¹ : Rˣ) = 1 := lam.mul_inv
    refine ⟨FreeAlgebra.lift R 0, (isAugmentation_iff_generators _ _ _).2 ⟨by simp, ?_⟩⟩
    rintro (p | p | ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩)
    · exact absurd (Subsingleton.elim _ _) p.2
    · exact absurd (Subsingleton.elim _ _) p.2
    · rw [Subsingleton.elim i 0, Subsingleton.elim j 0, hc, AlgHom.commutes,
        Algebra.algebraMap_self_apply]
      linear_combination h
    · rw [Subsingleton.elim i 0, Subsingleton.elim j 0, hd, AlgHom.commutes,
        Algebra.algebraMap_self_apply]
      linear_combination -(lam⁻¹ : Rˣ) * h - (1 - (V : R) * μ) * hlam
    · exact map_of_mem_homog (deg := Generator.degree) (k := 1) (by simp) one_ne_zero (by
        simpa [differential, Generator.degree] using differential_lowers lam μ U V [] (.e i j))
    · exact map_of_mem_homog (deg := Generator.degree) (k := 1) (by simp) one_ne_zero (by
        simpa [differential, Generator.degree] using differential_lowers lam μ U V [] (.f i j))

/-- For a word that closes to a knot the quadruples of complex numbers at which the framed DGA has
an augmentation form the augmentation variety in homogeneous coordinates. -/
theorem hasAugmentation_iff_mem_augmentationSet (hw : IsKnotWord n w) (lam μ U V : ℂˣ) :
    HasAugmentation (NgDGA.homog ℂ Generator.degree) (differential n lam μ U V w) ↔
      ![(lam : ℂ), (μ : ℂ), (U : ℂ), (V : ℂ)] ∈ augmentationSet n w :=
  (exists_congr fun _ => ⟨fun h => ⟨fun g hg => h.map_of_ne_zero _ hg _ (NgDGA.ι_mem_homog _ g),
    h.map_differential⟩, fun h => ⟨fun _ hk _ hp => map_of_mem_homog h.1 hk hp, h.2⟩⟩).trans
    (FurtherTheory.LinkAugmentation.coe_mem_augmentationSet_iff hw lam μ U V).symm

/-- The right-handed trefoil has an augmentation exactly at the zeros of a polynomial. -/
theorem hasAugmentation_trefoil (l m Q : ℂˣ) :
    HasAugmentation (NgDGA.homog ℂ Generator.degree)
        (differential 2 l m Q 1 [(0, true), (0, true), (0, true)]) ↔
      (Q ^ 3 - Q ^ 3 * l - Q ^ 2 * m + Q ^ 2 * l * m - 2 * Q * l * m ^ 2 + 2 * Q ^ 2 * l * m ^ 2 +
        Q * l * m ^ 3 - l ^ 2 * m ^ 3 - Q * l * m ^ 4 + l ^ 2 * m ^ 4 : ℂ) = 0 :=
  (exists_congr fun _ => ⟨fun h => ⟨fun g hg => h.map_of_ne_zero _ hg _ (NgDGA.ι_mem_homog _ g),
    h.map_differential⟩, fun h => ⟨fun _ hk _ hp => map_of_mem_homog h.1 hk hp, h.2⟩⟩).trans
    (exists_augmentation_trefoil l m Q)

end KnotDGA

section Matrices

/-- The matrix `A` on two strands. -/
theorem cordMatrix_two (μ V : R) :
    cordMatrix 2 μ V = !![algebraMap R _ (1 - V * μ), cord R 0 1;
      -(V * μ) • cord R 1 0, algebraMap R _ (1 - V * μ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cordMatrix, triangleMatrix, cord]

/-- The matrix `Â` on two strands. -/
theorem hatCordMatrix_two (μ U : R) :
    hatCordMatrix 2 μ U = !![algebraMap R _ (U - μ), U • cord R 0 1;
      -μ • cord R 1 0, algebraMap R _ (U - μ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hatCordMatrix, triangleMatrix, cord]

/-- The braid action on both matrices: `φ(A) = Φ^L A Φ^R` and `φ(Â) = Φ^L Â Φ^R`. -/
theorem map_braidAction_cordMatrix {n : ℕ} (μ U V : R) (w : List (Fin (n - 1) × Bool)) :
    (cordMatrix n μ V).map (braidAction R n w) =
        leftMatrix R n w * cordMatrix n μ V * rightMatrix R n w ∧
      (hatCordMatrix n μ U).map (braidAction R n w) =
        leftMatrix R n w * hatCordMatrix n μ U * rightMatrix R n w := by
  have h (x y : R) : (triangleMatrix x y (x + y) (ι R)).map (braidAction R n w) =
      leftMatrix R n w * triangleMatrix x y (x + y) (ι R) * rightMatrix R n w := by
    have hA : triangleMatrix x y (x + y) (ι R) = fun i j : Fin n =>
        if i = j then algebraMap R _ (x + y) else (if i < j then x else y) • cord R i j := by
      ext i j
      by_cases hij : i = j
      · simp [triangleMatrix, hij]
      · simp [triangleMatrix, hij, cord]
    rw [hA]
    exact map_braidAction_eq w x y
  constructor
  · have h1 := h 1 (-(V * μ))
    rwa [← sub_eq_add_neg] at h1
  · have h1 := h U (-μ)
    rwa [← sub_eq_add_neg] at h1

/-- On one strand `Λ` is `λ`, and for the right-handed trefoil it is `λ μ³ V / U` followed by `1`.
-/
theorem longitudeMatrix_values (lam μ U V : Rˣ) :
    longitudeMatrix 1 lam μ U V [] = !![(lam : R)] ∧
      longitudeMatrix 2 lam μ U V [(0, true), (0, true), (0, true)] =
        !![((lam * μ ^ 3 * (V * U⁻¹) : Rˣ) : R), 0; 0, 1] := by
  constructor
  · ext i j
    fin_cases i; fin_cases j
    simp [longitudeMatrix, longitudeDiagonal, ← FreeGroup.one_eq_mk]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [longitudeMatrix, (longitudeDiagonal_values lam μ U V).1]
    simp [longitudeDiagonal]

end Matrices

section Inclusion

variable {n : ℕ}

/-- The inclusion on the cords. -/
theorem cordInclusion_cord (i j : Fin n) :
    cordInclusion R n (cord R i j) = cord R i.castSucc j.castSucc := by
  by_cases h : i = j
  · simp [cord, h]
  · simp [cord, h, cordInclusion]

/-- The inclusion is injective. -/
theorem cordInclusion_injective : Function.Injective (cordInclusion R n) := by
  let f : CordAlgebra R (Fin (n + 1)) →ₐ[R] CordAlgebra R (Fin n) := FreeAlgebra.lift R fun p =>
    if h : p.1.1 ≠ Fin.last n ∧ p.1.2 ≠ Fin.last n then
      cord R (p.1.1.castPred h.1) (p.1.2.castPred h.2) else 0
  have h : f.comp (cordInclusion R n) = AlgHom.id R _ := FreeAlgebra.hom_ext <| funext fun p => by
    simp [f, cordInclusion, cord, p.2, Fin.castSucc_ne_last]
  exact Function.LeftInverse.injective (g := f) (AlgHom.congr_fun h)

/-- No cord that ends on the added strand is in the image. -/
theorem cord_last_notMem_range_cordInclusion [Nontrivial R] (i : Fin n) :
    cord R i.castSucc (Fin.last n) ∉ (cordInclusion R n).range := by
  rintro ⟨x, hx⟩
  let f : CordAlgebra R (Fin (n + 1)) →ₐ[R] R :=
    FreeAlgebra.lift R fun p => if p.1.2 = Fin.last n then 1 else 0
  have h : f.comp (cordInclusion R n) = FreeAlgebra.lift R 0 := FreeAlgebra.hom_ext <|
    funext fun p => by simp [f, cordInclusion, cord, p.2, Fin.castSucc_ne_last]
  have h' : (FreeAlgebra.lift R 0 : CordAlgebra R (Fin (n + 1)) →ₐ[R] R).comp (cordInclusion R n) =
      FreeAlgebra.lift R 0 := FreeAlgebra.hom_ext <|
    funext fun p => by simp [cordInclusion, cord, p.2]
  have e := (AlgHom.congr_fun h x).trans (AlgHom.congr_fun h' x).symm
  change f (cordInclusion R n x) = FreeAlgebra.lift R 0 (cordInclusion R n x) at e
  change cordInclusion R n x = _ at hx
  rw [hx] at e
  simp [f, cord, Fin.castSucc_ne_last] at e

/-- The matrices `Φ^L` and `Φ^R`, included in the cords on one more strand, are the coefficients of
the action on the cords that begin or end on the added strand. -/
theorem braidAction_added_strand (w : List (Fin (n - 1) × Bool)) (i : Fin n) :
    braidAction R (n + 1) (w.map widen) (cord R i.castSucc (Fin.last n)) =
        ∑ j, cordInclusion R n (leftMatrix R n w i j) * cord R j.castSucc (Fin.last n) ∧
      braidAction R (n + 1) (w.map widen) (cord R (Fin.last n) i.castSucc) =
        ∑ j, cord R (Fin.last n) j.castSucc * cordInclusion R n (rightMatrix R n w j i) := by
  have h : cordInclusion R n = cordEmb := FreeAlgebra.hom_ext <| funext fun p => by
    simp [cordInclusion, cordEmb_ι, cord, p.2]
  rw [h]
  exact extraStrand w i

end Inclusion

end Published3.KnotContact
