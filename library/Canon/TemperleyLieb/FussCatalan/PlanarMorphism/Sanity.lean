/-
Tests for morphisms out of the Fuss–Catalan planar algebra.
-/
import Canon.TemperleyLieb.FussCatalan.PlanarMorphism
import Canon.TemperleyLieb.FussCatalan.TangleValue.Sanity
import Canon.Lemmas.PlanarAlgebra.TensorPresentation
import Canon.Lemmas.TemperleyLieb.FussCatalan
import Canon.Lemmas.TemperleyLieb.ColouredAlgebra
import Canon.Lemmas.TemperleyLieb.FussCatalan.ColourZero
import Canon.Lemmas.TemperleyLieb.FussCatalan.TangleOperations
import Canon.TemperleyLieb.FussCatalan.Trace.Sanity
import Canon.Lemmas.TemperleyLieb.FussCatalan.SelfPresentation
import Canon.Lemmas.PlanarAlgebra.RelabelOperations

/-!
# Tests for morphisms out of the Fuss–Catalan planar algebra

When all loop values are `1`, the sum of the coefficients is a morphism to the planar algebra of
tensors on one colour.  With the loop values `2` and `1` the matrices of the colour `0` form a
morphism to the tensors on two colours, which sees shapes, labels and colours.  The zero maps are
none, nor are these morphisms for other loop values, nor the sum of coefficients into the tensors
on two colours, which respects products but not closed strings.  The matrices stay a morphism
when labels outside their image present other elements.  A morphism respects units, products and added strings.  The
identities are a morphism to the Fuss–Catalan planar algebra itself, and doubling one coefficient
at two points, which leaves the values of the tangles without boxes there unchanged, gives none.
-/

namespace TemperleyLiebB.FussCatalanPlanarMorphismSanity

open TemperleyLiebB FussCatalan PlanarAlgebraB PlanarAlgebraB.WordCalc

/-- The tensor planar algebra on one colour. -/
noncomputable abbrev oneColour :=
  Presentation.ofTensor ℚ Unit

variable {col : ℕ → Fin 2} {l m p : ℕ}

/-- In the presentation by tensors a box has the value of its label. -/
theorem ofTensor_box {R : Type*} [CommRing R] {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (n : ℕ) (x : Matrix (Fin n → I) (Fin n → I) R) :
    (Presentation.ofTensor R I).toFun n
      (MonoidAlgebra.of R _
        (TangleB.box (L := fun j => Matrix (Fin j → I) (Fin j → I) R) x)) = x := by
  rw [Presentation.ofTensor_toFun_of, Tensor.eval_box]

/-- The sum of the coefficients of a combination of coloured diagrams. -/
noncomputable def aug : (ColouredDiagram col l m →₀ ℚ) →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ fun _ => (1 : ℚ)

/-- With loop values `1` the sum of coefficients is multiplicative. -/
theorem aug_compose (x : ColouredDiagram col l m →₀ ℚ) (y : ColouredDiagram col m p →₀ ℚ) :
    aug (colouredCompose col (fun _ => 1) x y) = aug x * aug y := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => rw [map_add, LinearMap.add_apply, map_add, map_add, h₁, h₂, add_mul]
  | single D r =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y₁ y₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂, mul_add]
    | single D' s => simp [aug, colouredCompose_single_single, Finsupp.linearCombination_single]

/-- Moving diagrams keeps the sum of coefficients. -/
theorem aug_mapDomain {l' m' : ℕ} (f : ColouredDiagram col l m → ColouredDiagram col l' m')
    (x : ColouredDiagram col l m →₀ ℚ) : aug (Finsupp.mapDomain f x) = aug x := by
  rw [aug, aug, Finsupp.linearCombination_mapDomain]
  rfl

/-- The sum of coefficients, as a scalar matrix on the one colouring of `n` points. -/
noncomputable def sumCoeff (a : Fin 2 → ℚ) (n : ℕ) :
    FussCatalan ℚ a n →ₗ[ℚ] Matrix (Fin n → Unit) (Fin n → Unit) ℚ :=
  (basis ℚ a n).constr ℚ fun _ => 1

/-- The maps are the sums of coefficients. -/
theorem sumCoeff_eq (a : Fin 2 → ℚ) (n : ℕ) (x : FussCatalan ℚ a n) :
    sumCoeff a n x =
      aug (x : ColouredDiagram (colour 2) (n * 2) (n * 2) →₀ ℚ) •
        (1 : Matrix (Fin n → Unit) (Fin n → Unit) ℚ) := by
  have h : sumCoeff a n = (aug : (ColouredDiagram (colour 2) (n * 2) (n * 2) →₀ ℚ) →ₗ[ℚ] ℚ).smulRight
      (1 : Matrix (Fin n → Unit) (Fin n → Unit) ℚ) :=
    (basis ℚ a n).ext fun D => by
      rw [sumCoeff, Module.Basis.constr_basis, basis_apply]
      show (1 : Matrix (Fin n → Unit) (Fin n → Unit) ℚ) =
        aug (Finsupp.single D (1 : ℚ)) • (1 : Matrix (Fin n → Unit) (Fin n → Unit) ℚ)
      simp [aug, Finsupp.linearCombination_single]
  exact LinearMap.congr_fun h x

/-- The word of `n` letters on one colour. -/
noncomputable abbrev word (n : ℕ) : W ℚ Unit := wd (List.replicate n ())

/-- The operator of a slice on words of one colour multiplies by the sum of the coefficients of
the value of the slice. -/
theorem sliceOp_word (g : Slice fun j => FussCatalan ℚ (fun _ : Fin 2 => (1 : ℚ)) j) (c : ℕ)
    (h : g.Fits false c) :
    sliceOp (fun j x => sumCoeff (fun _ => 1) j x) g (word (c - g.top + g.bot)) =
      aug (sliceValue (fun _ => 1) g c h) • word c := by
  have cut : ∀ i q r : ℕ, word (i + q + r) = word i * word q * word r := fun i q r => by
    rw [word, List.replicate_add, List.replicate_add, wd_append, wd_append]
  have deg : ∀ n : ℕ, word n ∈ Deg ℚ Unit n := fun n => wd_mem_Deg' List.length_replicate
  rcases g with ⟨i, (_ | _) | ⟨j, x⟩⟩
  · have h' : i + 2 ≤ c := h
    show locAt i 0 cupOp (word (c - 2 + 0)) = aug (Finsupp.single _ (1 : ℚ)) • word c
    rw [show c - 2 + 0 = i + 0 + (c - 2 - i) by omega, cut,
      locAt_mul i 0 _ (deg i) (deg 0),
      show word 0 = (1 : W ℚ Unit) from wd_nil, cupOp_one]
    rw [show (pairElt : W ℚ Unit) = word 2 by simp [pairElt, word, List.replicate], ← cut]
    simp [aug, Finsupp.linearCombination_single]
    congr 1; omega
  · have h' : i ≤ c := h
    show locAt i 2 capOp (word (c - 0 + 2)) = aug (Finsupp.single _ (1 : ℚ)) • word c
    rw [show c - 0 + 2 = i + 2 + (c - i) by omega, cut, locAt_mul i 2 _ (deg i) (deg 2)]
    rw [show capOp (word 2) = (1 : W ℚ Unit) by simp [word, List.replicate, capOp_wd_pair],
      ← show word 0 = (1 : W ℚ Unit) from wd_nil, ← cut]
    simp [aug, Finsupp.linearCombination_single]
    congr 1; omega
  · have h' : i + j ≤ c ∧ shade false i = false := h
    show locAt i j (matOp (sumCoeff _ j x)) (word (c - j + j)) =
      aug (Finsupp.mapDomain _ (x : ColouredDiagram (colour 2) (j * 2) (j * 2) →₀ ℚ)) • word c
    rw [show c - j + j = i + j + (c - i - j) by omega, cut, locAt_mul i j _ (deg i) (deg j)]
    have hw : word j = wd (List.ofFn fun _ : Fin j => ()) := by
      rw [word, List.ofFn_const]
    have hm : matOp (sumCoeff _ j x) (word j) =
        aug (x : ColouredDiagram (colour 2) (j * 2) (j * 2) →₀ ℚ) • word j := by
      rw [hw, matOp_wd_ofFn, Fintype.sum_unique, sumCoeff_eq]
      rw [Matrix.smul_apply, Matrix.one_apply, if_pos (Subsingleton.elim _ _), smul_eq_mul, mul_one]
    rw [hm, mul_smul_comm, smul_mul_assoc, ← cut, show i + j + (c - i - j) = c by omega]
    congr 1
    exact (aug_mapDomain _ _).symm

/-- Operators that act by the sums of two combinations compose to one that acts by the sum of
their composite. -/
theorem scalar_comp {b c' c : ℕ} (X : ColouredDiagram (colour 2) (b * 2) (c' * 2) →₀ ℚ)
    (Y : ColouredDiagram (colour 2) (c' * 2) (c * 2) →₀ ℚ) (F : W ℚ Unit →ₗ[ℚ] W ℚ Unit)
    (hF : F (word c') = aug Y • word c) (G : W ℚ Unit →ₗ[ℚ] W ℚ Unit)
    (hG : G (word b) = aug X • word c') :
    F (G (word b)) = aug (colouredCompose (colour 2) (fun _ => 1) X Y) • word c := by
  rw [hG, map_smul, hF, smul_smul, aug_compose]

/-- The operator of a list on words of one colour multiplies by the sum of coefficients of its
value. -/
theorem wordOp_word : ∀ (w : List (Slice fun j => FussCatalan ℚ (fun _ : Fin 2 => (1 : ℚ)) j))
    (c b : ℕ) (h : Valid false c w b),
    wordOp (fun j x => sumCoeff (fun _ => 1) j x) w (word b) =
      aug (wordValue (fun _ => 1) w c b h) • word c
  | [], c, b, h => by
    have hcb : c = b := h
    subst hcb
    show word c = aug (Finsupp.single _ (1 : ℚ)) • word c
    simp [aug, Finsupp.linearCombination_single]
  | g :: w, c, b, h =>
    scalar_comp (wordValue (fun _ => 1) w _ b h.2) (sliceValue (fun _ => 1) g c h.1)
      (sliceOp _ g) (sliceOp_word g c h.1) (wordOp _ w) (wordOp_word w _ b h.2)

/-- With all loop values `1` the sum of coefficients is a morphism of planar algebras. -/
theorem isPlanarMorphism_sumCoeff :
    IsPlanarMorphism (fun _ : Fin 2 => (1 : ℚ)) oneColour (sumCoeff _) := by
  refine ⟨?_, fun n w h => ?_⟩
  · rw [sumCoeff, ← basis_id, Module.Basis.constr_basis]
  rw [Presentation.ofTensor_toFun_of, sumCoeff_eq, TangleB.relabel_ofWord,
    Tensor.eval_ofWord]
  have hop : wordOp (fun _ x => x) (w.map (Slice.relabel fun j x => sumCoeff (fun _ => 1) j x)) =
      wordOp (fun j x => sumCoeff (fun _ => 1) j x) w := by
    induction w generalizing n with
    | nil => rfl
    | cons g w ih =>
      have : ∀ v : List (Slice fun j => FussCatalan ℚ (fun _ : Fin 2 => (1 : ℚ)) j),
          wordOp (fun _ x => x) (v.map (Slice.relabel fun j x => sumCoeff (fun _ => 1) j x)) =
            wordOp (fun j x => sumCoeff (fun _ => 1) j x) v := by
        intro v
        induction v with
        | nil => rfl
        | cons g v ihv =>
          rw [List.map_cons, wordOp_cons, wordOp_cons, ihv]
          rcases g with ⟨i, (_ | _) | x⟩ <;> rfl
      exact this (g :: w)
  rw [hop]
  ext α β
  have hα : List.ofFn α = List.replicate n () := by
    rw [← List.ofFn_const]
  have hβ : List.ofFn β = List.replicate n () := by
    rw [← List.ofFn_const]
  rw [toMat_apply, hα, hβ, wordOp_word w n n h, cf_smul, cf_wd, if_pos rfl, mul_one,
    Matrix.smul_apply, Subsingleton.elim α β, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  rfl

/-- The zero maps are not a morphism: the level `0` map is not unital. -/
theorem not_isPlanarMorphism_zero (a : Fin 2 → ℚ) :
    ¬ IsPlanarMorphism a oneColour fun n =>
      (0 : FussCatalan ℚ a n →ₗ[ℚ] Matrix (Fin n → Unit) (Fin n → Unit) ℚ) := by
  rintro ⟨h, -⟩
  exact zero_ne_one (congrFun (congrFun h default) default)

/-- With the loop values `2`, `3` the sum of coefficients is not a morphism: a closed string
is worth `6` on one side and `1` on the other. -/
theorem not_isPlanarMorphism_sumCoeff :
    ¬ IsPlanarMorphism ![(2 : ℚ), 3] oneColour (sumCoeff _) := by
  rintro ⟨-, h⟩
  have h0 := h 0 [Slice.cap 0, Slice.cup 0] ⟨le_rfl, le_rfl, rfl⟩
  rw [FussCatalanTangleValueSanity.tangleValue_circle.1] at h0
  replace h0 := (sumCoeff_eq ![(2 : ℚ), 3] 0
    (Finsupp.single (ColouredDiagram.id (colour 2) (0 * 2)) 6)).symm.trans h0
  rw [Presentation.ofTensor_toFun_of] at h0
  erw [TangleB.relabel_ofWord] at h0
  rw [Tensor.eval_ofWord] at h0
  have h1 := congrFun (congrFun h0 default) default
  rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, toMat_apply] at h1
  have e : aug (Finsupp.single (ColouredDiagram.id (colour 2) (0 * 2)) (6 : ℚ)) = 6 := by
    simp [aug, Finsupp.linearCombination_single]
  erw [e] at h1
  have e' : (wordOp (fun _ x => x) ([Slice.cap 0, Slice.cup 0] :
      List (Slice fun k => Matrix (Fin k → Unit) (Fin k → Unit) ℚ))) (word 0) = word 0 := by
    show locAt 0 2 capOp (locAt 0 0 cupOp (word 0)) = word 0
    have d0 : word 0 ∈ Deg ℚ Unit 0 := wd_mem_Deg' List.length_replicate
    have h00 : word 0 = word 0 * word 0 * word 0 := by simp [word, wd_nil]
    have hp : cupOp (word 0) = (wd [(), ()] : W ℚ Unit) := by
      simp [word, wd_nil, cupOp, pairElt]
    rw [h00, locAt_mul 0 0 _ d0 d0, hp, locAt_mul 0 2 _ d0 (wd_mem_Deg' rfl), capOp_wd_pair,
      if_pos rfl, show (1 : W ℚ Unit) = word 0 from wd_nil.symm]
  have e'' : cf (List.ofFn (default : Fin 0 → Unit)) (word 0 : W ℚ Unit) = 1 := by simp [cf_wd]
  simp only [List.map_cons, List.map_nil] at h1
  have h2 : (6 : ℚ) = 1 := by
    refine h1.trans ?_
    rw [show List.ofFn (default : Fin 0 → Unit) = List.replicate 0 () from rfl]
    exact (congrArg (cf (List.replicate 0 ())) e').trans e''
  norm_num at h2

/-! ### The matrices of one colour -/

section Colour

open ColourModel FussCatalanColourZero

/-- **A morphism that sees the shape of tangles, their labels and the colours**: with the loop
values `2` and `1`, the matrices of the colour `0` form a morphism to the tensors on two
colours. -/
theorem isPlanarMorphism_colourZero :
    IsPlanarMorphism ![(2 : ℤ), 1] (Presentation.ofTensor ℤ Bool) (colourZero ![2, 1]) := by
  refine ⟨colourZero_zero_one, fun n w h => ?_⟩
  rw [Presentation.ofTensor_toFun_of]
  exact colourZero_tangleValue (fun _ x => x) (fun _ _ => rfl) n w h

open Classical in
/-- The labels with two matrices on one point that are not scalar exchanged. -/
noncomputable def swapLabels :
    ∀ j, Matrix (Fin j → Bool) (Fin j → Bool) ℤ → Matrix (Fin j → Bool) (Fin j → Bool) ℤ
  | 1 => Equiv.swap (Matrix.single (fun _ => false) (fun _ => false) 1)
      (Matrix.single (fun _ => false) (fun _ => false) 2)
  | _ => fun x => x

/-- The tensors on two colours, presented with these labels exchanged: a planar algebra that is
whose boxes do not all present their labels. -/
noncomputable def swapped : Presentation ℤ (fun j => Matrix (Fin j → Bool) (Fin j → Bool) ℤ)
    (fun j => Matrix (Fin j → Bool) (Fin j → Bool) ℤ) (inclMat ℤ Bool) where
  toFun := Tensor.toFun swapLabels
  surjective := Tensor.toFun_surjective _ fun j => by
    rcases j with _ | _ | j
    · exact Function.surjective_id
    · exact Equiv.surjective _
    · exact Function.surjective_id
  incl_injective := inclMat_injective
  map_addStrand := Tensor.toFun_addStrand _
  annular := fun _ _ A x h => Tensor.toFun_annular _ A x h

/-- The matrices of the colour `0` are a morphism there too: the operations of tangles on their
values are those of the tensors, whatever the labels of the other matrices present. -/
theorem isPlanarMorphism_swapped :
    IsPlanarMorphism ![(2 : ℤ), 1] swapped (colourZero ![2, 1]) := by
  refine ⟨colourZero_zero_one, fun n w h => ?_⟩
  refine (colourZero_tangleValue swapLabels ?_ n w h).trans (Tensor.toFun_of swapLabels n _).symm
  rintro (_ | _ | j) x
  · rfl
  · obtain ⟨c, hc⟩ := exists_colourZero_one_eq_smul x
    show swapLabels 1 (colourZero ![2, 1] 1 x) = _
    simp only [swapLabels]
    refine Equiv.swap_apply_of_ne_of_ne (fun e => ?_) (fun e => ?_)
    · rw [hc] at e
      have h0 := congrFun (congrFun e fun _ => false) fun _ => false
      have h1 := congrFun (congrFun e fun _ => true) fun _ => true
      simp [Matrix.single, funext_iff] at h0 h1
      omega
    · rw [hc] at e
      have h0 := congrFun (congrFun e fun _ => false) fun _ => false
      have h1 := congrFun (congrFun e fun _ => true) fun _ => true
      simp [Matrix.single, funext_iff] at h0 h1
      omega
  · rfl

/-- The same matrices are no morphism when the loop values of the colours are exchanged: a
closed string of the colour `0` is worth `2`. -/
theorem not_isPlanarMorphism_colourZero :
    ¬ IsPlanarMorphism ![(1 : ℤ), 3] (Presentation.ofTensor ℤ Bool) (colourZero ![1, 3]) := by
  rintro ⟨-, h⟩
  have h0 := h 0 [Slice.cap 0, Slice.cup 0] ⟨le_rfl, le_rfl, rfl⟩
  obtain ⟨D, e, hD, hm⟩ := exists_wordValue_eq ![(1 : ℤ), 3] (k := 2)
    [Slice.cap 0, Slice.cup 0] 0 0 ⟨le_rfl, le_rfl, rfl⟩ ⟨le_rfl, le_rfl, rfl⟩
  rw [Presentation.ofTensor_toFun_of] at h0
  erw [TangleB.relabel_ofWord] at h0
  rw [Tensor.eval_ofWord,
    show tangleValue ![(1 : ℤ), 3] (n := 0) [Slice.cap 0, Slice.cup 0] ⟨le_rfl, le_rfl, rfl⟩ =
      Finsupp.single D (∏ i, ![(1 : ℤ), 3] i ^ e i) from hD] at h0
  have h1 : colour0 0 0 (Finsupp.single D (∏ i, ![(1 : ℤ), 3] i ^ e i)) =
      (2 : ℤ) ^ e 0 • mat 0 0 0 D.1 := h0.trans (hm 0)
  have hc : toMat 0 0 (wordOp (boxMat (k := 2) (0 : Fin 2)) [Slice.cap 0, Slice.cup 0])
      default default = 2 := by
    simp only [toMat_apply, wordOp_cons, wordOp_nil, Slice.cap, Slice.cup, LinearMap.comp_apply,
      LinearMap.id_apply, sliceOp, kindBot, kindOp, List.ofFn_zero]
    simp [cupOp, pairElt, wd_nil]
    rw [← wd_nil, locAt_wd]
    simp [wd_nil, locAt_wd, capOp_wd_pair, cf_add]
    simp [← wd_nil, cf_wd]
  have h2 := congrFun (congrFun (hm 0) default) default
  rw [hc] at h2
  have h3 := congrFun (congrFun h1 default) default
  simp only [colour0, Finsupp.linearCombination_single, Matrix.smul_apply, smul_eq_mul,
    Fin.prod_univ_two] at h2 h3
  rw [show mat 0 0 0 D.1 default default = 1 by
    rw [show (default : Fin 0 → Bool) = fun _ => false from Subsingleton.elim _ _, mat_false]] at h2 h3
  simp at h2 h3
  have h4 : Odd ((3 : ℤ) ^ e 1) := Odd.pow (by decide)
  rw [h3, ← h2] at h4
  exact absurd h4 (by decide)

end Colour

/-! ### Consequences -/

/-- On the image of a morphism the boxes present their labels. -/
theorem isPlanarMorphism_box {k : ℕ} [NeZero k] {K : Type*} [CommRing K] {a : Fin k → K}
    {P : ℕ → Type*} [∀ n, Ring (P n)] [∀ n, Algebra K (P n)]
    {incl : ∀ n, P n →ₐ[K] P (n + 1)} {Φ : Presentation K P P incl}
    {Ψ : ∀ n, FussCatalan K a n →ₗ[K] P n} (h : IsPlanarMorphism a Φ Ψ) (n : ℕ)
    (x : FussCatalan K a n) :
    Φ.toFun n (MonoidAlgebra.of K _ (TangleB.box (Ψ n x))) = Ψ n x := by
  have key : ∀ T : TangleB (fun j => FussCatalan K a j) false n n,
      Ψ n (tangleMap a T) =
        Φ.toFun n (MonoidAlgebra.of K _ (TangleB.relabel (fun j => Ψ j) T)) := by
    rintro ⟨w⟩
    exact h.2 n w.1 w.2
  exact (key (TangleB.box x)).symm.trans (congrArg (Ψ n) (tangleMap_box a x))

/-- A morphism fixes the units and respects products and added strings. -/
theorem isPlanarMorphism_hom {k : ℕ} [NeZero k] {K : Type*} [CommRing K] {a : Fin k → K}
    {P : ℕ → Type*} [∀ n, Ring (P n)] [∀ n, Algebra K (P n)]
    {incl : ∀ n, P n →ₐ[K] P (n + 1)} {Φ : Presentation K P P incl}
    {Ψ : ∀ n, FussCatalan K a n →ₗ[K] P n} (h : IsPlanarMorphism a Φ Ψ) (n : ℕ) :
    Ψ n (1 : FussCatalan K a n) = 1 ∧ (∀ x y, Ψ n (x * y) = Ψ n x * Ψ n y) ∧
      ∀ x, Ψ (n + 1) (FussCatalan.incl a n x) = incl n (Ψ n x) := by
  have key : ∀ (m : ℕ) (T : TangleB (fun j => FussCatalan K a j) false m m),
      Ψ m (tangleMap a T) =
        Φ.toFun m (MonoidAlgebra.of K _ (TangleB.relabel (fun j => Ψ j) T)) := by
    rintro m ⟨w⟩
    exact h.2 m w.1 w.2
  have hbox := isPlanarMorphism_box h
  have hb : ∀ (m : ℕ) (x : FussCatalan K a m),
      TangleB.relabel (fun j => Ψ j) (TangleB.box x) = TangleB.box (Ψ m x) := fun m x => rfl
  refine ⟨?_, fun x y => ?_, fun x => ?_⟩
  · rw [← tangleMap_one a, key, TangleB.relabel_one, map_one, map_one]
  · rw [← tangleMap_box a x, ← tangleMap_box a y, ← tangleMap_mul, key, TangleB.relabel_mul,
      map_mul, map_mul, hb, hb, hbox, hbox, tangleMap_box, tangleMap_box]
  · have e : FussCatalan.incl a n x = tangleMap a (TangleB.box x).addStrand := by
      rw [tangleMap_addStrand, tangleMap_box]
    rw [e, key]
    exact (Φ.map_addStrand n (TangleB.box (Ψ n x))).trans (congrArg (incl n) (hbox n _))

/-- The sum of coefficients into the tensors on two colours. -/
noncomputable def sumCoeffBool (a : Fin 2 → ℚ) (n : ℕ) :
    FussCatalan ℚ a n →ₗ[ℚ] Matrix (Fin n → Bool) (Fin n → Bool) ℚ :=
  (basis ℚ a n).constr ℚ fun _ => 1

/-- The sum of coefficients into the tensors on two colours respects units and products when all
loop values are `1`, but it is no morphism: a closed string is worth `2` there. -/
theorem not_isPlanarMorphism_sumCoeffBool :
    ¬ IsPlanarMorphism (fun _ : Fin 2 => (1 : ℚ)) (Presentation.ofTensor ℚ Bool)
      (sumCoeffBool _) := by
  rintro ⟨-, h⟩
  have h0 := h 0 [Slice.cap 0, Slice.cup 0] ⟨le_rfl, le_rfl, rfl⟩
  obtain ⟨D, e, hD, -⟩ := exists_wordValue_eq (fun _ : Fin 2 => (1 : ℚ)) (k := 2)
    [Slice.cap 0, Slice.cup 0] 0 0 ⟨le_rfl, le_rfl, rfl⟩ ⟨le_rfl, le_rfl, rfl⟩
  rw [show tangleValue (fun _ : Fin 2 => (1 : ℚ)) (n := 0) [Slice.cap 0, Slice.cup 0]
      ⟨le_rfl, le_rfl, rfl⟩ = (basis ℚ (fun _ : Fin 2 => (1 : ℚ)) 0 D :
        FussCatalan ℚ (fun _ : Fin 2 => (1 : ℚ)) 0) from
    hD.trans (by rw [basis_apply]; simp), sumCoeffBool, Module.Basis.constr_basis,
    Presentation.ofTensor_toFun_of] at h0
  erw [TangleB.relabel_ofWord] at h0
  rw [Tensor.eval_ofWord] at h0
  have h1 := congrFun (congrFun h0 default) default
  simp only [List.map_cons, List.map_nil, toMat_apply, wordOp_cons, wordOp_nil,
    LinearMap.comp_apply, LinearMap.id_apply, sliceOp, kindBot, kindOp, List.ofFn_zero,
    Slice.cap, Slice.cup, Slice.relabel, Matrix.one_apply_eq] at h1
  simp [cupOp, pairElt, wd_nil] at h1
  rw [← wd_nil, locAt_wd] at h1
  simp [wd_nil, locAt_wd, capOp_wd_pair, cf_add] at h1
  simp [← wd_nil, cf_wd] at h1

/-- For all loop values the identities are a morphism to the Fuss–Catalan planar algebra itself. -/
theorem exists_isPlanarMorphism_id {K : Type*} [CommRing K] {k : ℕ} [NeZero k] (a : Fin k → K) :
    ∃ (ι : ∀ j, FussCatalan K a j →ₐ[K] FussCatalan K a (j + 1))
      (Φ : Presentation K (fun j => FussCatalan K a j) (fun j => FussCatalan K a j) ι),
      IsPlanarMorphism a Φ fun _ => LinearMap.id := by
  obtain ⟨ι, Φ, hΦ⟩ := exists_presentation_tangleMap a
  refine ⟨ι, Φ, rfl, fun n w h => ?_⟩
  rw [hΦ]
  exact (congrArg (tangleMap a) (TangleB.relabel_id (TangleB.ofWord w h))).symm

/-- Doubling the coefficient of the generator with the inner arcs. -/
noncomputable def twist : ∀ n,
    FussCatalan ℚ ![(2 : ℚ), 3] n →ₗ[ℚ] FussCatalan ℚ ![(2 : ℚ), 3] n
  | 2 => LinearMap.id + ((basis ℚ _ 2).coord FussCatalanTraceSanity.dF).smulRight
      (blockGen _ 2 1 1 le_rfl one_lt_two one_le_two)
  | _ => LinearMap.id

/-- The twist fixes the unit, the generator with nested arcs, hence the values of all tangles
without boxes at two points, but it is no morphism: it does not respect boxes. -/
theorem not_isPlanarMorphism_twist :
    twist 2 1 = 1 ∧
      twist 2 (blockGen _ 2 1 2 le_rfl one_lt_two le_rfl) =
        blockGen _ 2 1 2 le_rfl one_lt_two le_rfl ∧
      ∀ (ι : ∀ j, FussCatalan ℚ ![(2 : ℚ), 3] j →ₐ[ℚ] FussCatalan ℚ ![(2 : ℚ), 3] (j + 1))
        (Φ : Presentation ℚ (fun j => FussCatalan ℚ ![(2 : ℚ), 3] j)
          (fun j => FussCatalan ℚ ![(2 : ℚ), 3] j) ι),
        ¬ IsPlanarMorphism ![(2 : ℚ), 3] Φ twist := by
  obtain ⟨hIF, hIE, hFE⟩ := FussCatalanTraceSanity.diagrams_two_ne
  have hI : (1 : FussCatalan ℚ ![(2 : ℚ), 3] 2) = basis ℚ _ 2 FussCatalanTraceSanity.dI := rfl
  have hE : blockGen (K := ℚ) ![(2 : ℚ), 3] 2 1 2 le_rfl one_lt_two le_rfl =
      basis ℚ _ 2 FussCatalanTraceSanity.dE := rfl
  have hF : blockGen (K := ℚ) ![(2 : ℚ), 3] 2 1 1 le_rfl one_lt_two one_le_two =
      basis ℚ _ 2 FussCatalanTraceSanity.dF := rfl
  refine ⟨by simp [twist, hI, hIF],
    by simp [twist, hE, hFE.symm], fun ι Φ hM => ?_⟩
  have hbox := isPlanarMorphism_box hM
  have hv : ∀ T : TangleB (fun j => FussCatalan ℚ ![(2 : ℚ), 3] j) false 2 2,
      twist 2 (tangleMap _ T) =
        Φ.toFun 2 (MonoidAlgebra.of ℚ _ (TangleB.relabel (fun j => twist j) T)) := fun T => by
    obtain ⟨w, h, rfl⟩ := T.exists_ofWord
    exact hM.2 2 w h
  have h := hv (TangleB.box (blockGen (K := ℚ) ![(2 : ℚ), 3] 2 1 1 le_rfl one_lt_two one_le_two) *
    TangleB.box (blockGen (K := ℚ) ![(2 : ℚ), 3] 2 1 1 le_rfl one_lt_two one_le_two))
  rw [tangleMap_mul, tangleMap_box, TangleB.relabel_mul, Φ.toFun_of_mul] at h
  erw [TangleB.relabel_box, hbox] at h
  have hsq := (FussCatalanTraceSanity.blockGen_mul_self (K := ℚ) ![(2 : ℚ), 3]).1
  have ht : twist 2 (blockGen (K := ℚ) ![(2 : ℚ), 3] 2 1 1 le_rfl one_lt_two one_le_two) =
      (2 : ℚ) • blockGen (K := ℚ) ![(2 : ℚ), 3] 2 1 1 le_rfl one_lt_two one_le_two := by
    simp [twist, hF, two_smul]
  rw [hsq, map_smul, ht, smul_smul, smul_mul_smul_comm, hsq, smul_smul] at h
  have h2 := congrArg (fun y => (basis ℚ ![(2 : ℚ), 3] 2).repr y FussCatalanTraceSanity.dF) h
  simp [hF] at h2
  norm_num at h2

end TemperleyLiebB.FussCatalanPlanarMorphismSanity
