import Canon.RepresentationTheory.Soergel.Diagrammatic.Karoubi
import Canon.Lemmas.ComplementaryLemmas.Soergel.Standardization.Witnesses.A1
import Mathlib.CategoryTheory.Idempotents.Biproducts
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

universe u

open Module CategoryTheory CategoryTheory.Limits MonoidalCategory CategoryTheory.Idempotents

namespace CoxeterMatrix.Realization

variable {B : Type u} {M : CoxeterMatrix B} {k h : Type*} [CommRing k] [AddCommGroup h]
  [Module k h] [Module.Free k h] [Module.Finite k h] {P : M.Realization k h} {W : Type*}
  [Group W] {cs : CoxeterSystem M W}

local notation "𝓡" => SymmetricAlgebra k (Dual k h)
local notation "𝓠" => FractionRing (SymmetricAlgebra k (Dual k h))

namespace DiagrammaticHeckeModel

variable {D : P.DiagrammaticHeckeModel cs} (G : D.Grading)

/-- In `DC₂` the start dot is a (degree-0) morphism `𝟙(0) → B_s(1)`.
Catalogue: rt-def-category-dc2. -/
theorem startDot_shiftedSumCat (s : B) :
    ∃ f : (Mat_.embedding G.Shifted).obj ⟨𝟙_ D.C, 0⟩ ⟶
      (Mat_.embedding G.Shifted).obj ⟨D.gens.obj s, 1⟩,
      (f PUnit.unit PUnit.unit).1 = D.gens.startDot s :=
  ⟨(Mat_.embedding G.Shifted).map ⟨D.gens.startDot s, by simpa using G.startDot_mem s⟩, rfl⟩

/-- A morphism `𝟙(0) → B_s(0)` of `DC₂` whose underlying map is the start dot forces the dot to be
zero: maps of nonzero degree are not morphisms between equal shifts.
Catalogue: rt-def-category-dc2. -/
theorem startDot_eq_zero_of_unshifted (s : B)
    (f : (⟨𝟙_ D.C, 0⟩ : G.Shifted) ⟶ ⟨D.gens.obj s, 0⟩) (hf : f.1 = D.gens.startDot s) :
    D.gens.startDot s = 0 := by
  have h0 : D.gens.startDot s ∈ G.deg _ _ 0 := by simpa [hf] using f.2
  have hd : Disjoint (G.deg (𝟙_ D.C) (D.gens.obj s) 0) (G.deg _ _ 1) :=
    (G.isInternal _ _).submodule_iSupIndep.pairwiseDisjoint (show (0 : ℤ) ≠ 1 by decide)
  exact Submodule.disjoint_def.1 hd _ h0 (G.startDot_mem s)

/-- `DC = Kar(DC₂)` is idempotent complete.
Catalogue: rt-def-karoubi-envelope-idempotent-completion. -/
theorem karoubiEnvelope_isIdempotentComplete : IsIdempotentComplete (KaroubiEnvelope G) :=
  inferInstance

/-- `DC` has finite direct sums (and a zero object).
Catalogue: rt-def-karoubi-envelope-idempotent-completion. -/
theorem karoubiEnvelope_hasFiniteBiproducts : HasFiniteBiproducts (KaroubiEnvelope G) :=
  Karoubi.karoubi_hasFiniteBiproducts

end DiagrammaticHeckeModel

namespace LocalizedDiagrammaticCategory

variable (DQ : P.LocalizedDiagrammaticCategory cs)

/-- The empty subsequence `e = 0⋯0` gives the unit object: `Q_{0⋯0} = 𝟙`.
Catalogue: rt-con-subsequence-standard-object-qe. -/
theorem subsequenceObject_false (x : List B) :
    DQ.subsequenceObject x (fun _ ↦ false) = (toKaroubi DQ.C).obj (𝟙_ DQ.C) := by
  have hx : ∀ x : List B, subword x (fun _ ↦ false) = [] := fun x ↦ by
    induction x with
    | nil => rfl
    | cons s x ih => exact ih
  simp only [subsequenceObject, hx]
  rfl

/-- For `x = st` and `e = 01`, `Q_e = Q_t` (the letters with `e_k = 1`, in order).
Catalogue: rt-con-subsequence-standard-object-qe. -/
theorem subsequenceObject_pair (s t : B) :
    (DQ.subsequenceObject [s, t] ![false, true]).X = DQ.gens.obj t ⊗ 𝟙_ DQ.C :=
  rfl

/-- If `α_s` is invertible in `Q`, the start dot `𝟙 → B_s` followed by the projection onto `Q_s`
is zero: `Q_s` is the summand of `B_s ≅ Q ⊕ Q_s` complementary to the unit.
Catalogue: rt-con-subsequence-standard-object-qe. -/
theorem startDot_comp_subsequenceObject_true (s : B)
    (ha : IsUnit (algebraMap 𝓡 𝓠 (SymmetricAlgebra.ι k _ (P.root s)))) :
    DQ.gens.startDot s ≫ (ρ_ _).inv ≫ (DQ.subsequenceObject [s] (fun _ ↦ true)).p = 0 := by
  have h : DQ.gens.startDot s ≫ DQ.idem s true = 0 := by
    simp only [idem, cond_true, Preadditive.comp_sub, Category.comp_id]
    rw [← Category.assoc (DQ.gens.startDot s), DQ.barbell, ← DQ.boxQ_algebraMap,
      ← Category.assoc, ← End.mul_def, ← map_mul, Ring.inverse_mul_cancel _ ha, map_one,
      End.one_def, Category.id_comp, sub_self]
  change DQ.gens.startDot s ≫ (ρ_ _).inv ≫ (DQ.idem s true ⊗ₘ 𝟙 (𝟙_ DQ.C)) = 0
  rw [tensorHom_id, ← rightUnitor_inv_naturality, reassoc_of% h, zero_comp]

variable {DQ} {Dstd : P.StandardDiagrammaticCategory cs}

/-- The unit `𝟙` (the empty reflection sequence, `e = 0`) is a direct summand of `G(B_s)`.
Catalogue: rt-con-quasi-inverse-functor-g-std. -/
theorem StandardizationInverse.unit_retract (G : DQ.StandardizationInverse Dstd) (s : B) :
    ∃ (i : (Mat_.embedding Dstd.C).obj (𝟙_ Dstd.C) ⟶ G.functor.obj ((toKaroubi _).obj (DQ.word [s])))
      (p : G.functor.obj ((toKaroubi _).obj (DQ.word [s])) ⟶ (Mat_.embedding Dstd.C).obj (𝟙_ Dstd.C)),
      i ≫ p = 𝟙 _ := by
  let N : Mat_ Dstd.C := ⟨Fin [s].length → Bool, fun e ↦ Dstd.word (subword [s] e)⟩
  have h : (Mat_.embedding Dstd.C).obj (𝟙_ Dstd.C) =
      (Mat_.embedding Dstd.C).obj (N.X fun _ ↦ false) := rfl
  exact ⟨eqToHom h ≫ biproduct.ι (fun e ↦ (Mat_.embedding Dstd.C).obj (N.X e)) (fun _ ↦ false) ≫
      N.isoBiproductEmbedding.inv ≫ (G.objWord [s]).inv,
    (G.objWord [s]).hom ≫ N.isoBiproductEmbedding.hom ≫ biproduct.π _ (fun _ ↦ false) ≫
      eqToHom h.symm,
    by simp only [Category.assoc, Iso.inv_hom_id_assoc, biproduct.ι_π_self_assoc, eqToHom_trans,
      eqToHom_refl]⟩

open ComplementaryLemmas.Standardization

/-- A map `𝟙 → 𝟙` in an empty context is the map itself. -/
theorem ctxOf_nil {C : Type*} [Category C] [MonoidalCategory C] (obj : B → C)
    (g : StandardGraphs.wordOf obj [] ⟶ StandardGraphs.wordOf obj []) :
    StandardGraphs.ctxOf obj [] [] g = g := by
  change (λ_ (𝟙_ C)).inv ≫ ((λ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ (g : 𝟙_ C ⟶ 𝟙_ C) ≫ (λ_ (𝟙_ C)).hom) ▷ 𝟙_ C ≫
    (λ_ (𝟙_ C)).hom = g
  monoidal

/-- Restricted to the summand `x^e`, a matrix is its row `e`. -/
theorem summand_comp {x : List B} (e : Fin x.length → Bool) {N : Mat_ Dstd.C}
    (X : (⟨Fin x.length → Bool, fun e ↦ Dstd.word (subword x e)⟩ : Mat_ Dstd.C) ⟶ N) (i : PUnit)
    (j : N.ι) : (summand Dstd x e ≫ X) i j = X e j := by
  refine (Mat_.comp_apply _ _ _ _).trans ((Finset.sum_eq_single e (fun e' _ he ↦ ?_)
    fun he ↦ absurd (Finset.mem_univ e) he).trans ?_)
  · exact (congrArg (· ≫ X e' j) (dif_neg he.symm)).trans Limits.zero_comp
  · exact (congrArg (· ≫ X e j) (dif_pos rfl)).trans (Category.id_comp _)

/-- `G(φ)` for a map `φ : B_x → B_y`, as a matrix of maps of `D^std` between reflection sequences. -/
noncomputable def StandardizationInverse.matrix (G : DQ.StandardizationInverse Dstd) {x y : List B}
    (φ : DQ.word x ⟶ DQ.word y) (e : Fin x.length → Bool) (f : Fin y.length → Bool) :
    Dstd.word (subword x e) ⟶ Dstd.word (subword y f) :=
  ((G.objWord x).inv ≫ G.functor.map ((toKaroubi _).map φ) ≫ (G.objWord y).hom) e f

/-- The row `e` of the matrix of `φ` is the image of the restriction of `φ` to the summand `Q_e`. -/
theorem StandardizationInverse.matrix_apply (G : DQ.StandardizationInverse Dstd) {x y : List B}
    (φ : DQ.word x ⟶ DQ.word y) (e : Fin x.length → Bool) (f : Fin y.length → Bool) :
    G.matrix φ e f = ((G.objReflection (subword x e)).inv ≫
      G.functor.map (inclusion DQ x e ≫ (toKaroubi _).map φ) ≫ (G.objWord y).hom) PUnit.unit f := by
  have h : (G.objReflection (subword x e)).inv ≫ G.functor.map (inclusion DQ x e) =
      summand Dstd x e ≫ (G.objWord x).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact G.map_inclusion x e
  rw [G.functor.map_comp, Category.assoc, reassoc_of% h, summand_comp]
  rfl

/-- Two maps of `D_Q` with the same matrix are equal.
Catalogue: rt-con-quasi-inverse-functor-g-std. -/
theorem StandardizationInverse.eq_of_matrix_eq (G : DQ.StandardizationInverse Dstd) {x y : List B}
    {φ φ' : DQ.word x ⟶ DQ.word y} (h : ∀ e f, G.matrix φ e f = G.matrix φ' e f) : φ = φ' := by
  have h' : (G.objWord x).inv ≫ G.functor.map ((toKaroubi _).map φ) ≫ (G.objWord y).hom =
      (G.objWord x).inv ≫ G.functor.map ((toKaroubi _).map φ') ≫ (G.objWord y).hom :=
    Mat_.hom_ext _ _ h
  rw [cancel_epi, cancel_mono] at h'
  have := G.faithful
  exact (toKaroubi _).map_injective (G.functor.map_injective h')

/-- If `φ`, restricted to the summand `Q_e` of `B_x`, runs into the summand `Q_f` of `B_y` as the
dashed map of `ψ'`, which `G` sends to `ψ`, then `ψ` is the only entry of row `e` of its matrix. -/
theorem StandardizationInverse.matrix_eq (G : DQ.StandardizationInverse Dstd) {x y : List B}
    {φ : DQ.word x ⟶ DQ.word y} {e : Fin x.length → Bool} {f : Fin y.length → Bool}
    {ψ' : DQ.word (subword x e) ⟶ DQ.word (subword y f)}
    {ψ : Dstd.word (subword x e) ⟶ Dstd.word (subword y f)}
    (hψ : Sends G.functor G.objReflection ψ' ψ)
    (h : inclusion DQ x e ≫ (toKaroubi _).map φ = dashed DQ ψ' ≫ inclusion DQ y f) :
    G.matrix φ e f = ψ ∧ ∀ f', f' ≠ f → G.matrix φ e f' = 0 := by
  have key : ∀ f', G.matrix φ e f' = ψ ≫ summand Dstd y f PUnit.unit f' := by
    intro f'
    have h' : G.functor.map (dashed DQ ψ') ≫ (G.objReflection _).hom =
      (G.objReflection _).hom ≫ (Mat_.embedding _).map ψ := hψ
    rw [G.matrix_apply, h, G.functor.map_comp, Category.assoc, G.map_inclusion, reassoc_of% h',
      Iso.inv_hom_id_assoc]
    exact (Mat_.comp_apply _ _ _ _).trans (Fintype.sum_unique (ι := PUnit) _)
  refine ⟨(key f).trans ?_, fun f' hf ↦ (key f').trans ?_⟩
  · exact (congrArg (ψ ≫ ·) (dif_pos rfl)).trans (Category.comp_id _)
  · exact (congrArg (ψ ≫ ·) (dif_neg hf.symm)).trans Limits.comp_zero

/-- With no strands at its boundary, a map is its own dashed map. -/
theorem dashed_nil (φ : 𝟙_ DQ.C ⟶ 𝟙_ DQ.C) (e f : Fin 0 → Bool) :
    inclusion DQ [] e ≫ (toKaroubi _).map (show DQ.word [] ⟶ DQ.word [] from φ) =
      dashed DQ (y := []) (z := []) φ ≫ inclusion DQ [] f := by
  refine Karoubi.hom_ext _ _ ?_
  change (𝟙 (𝟙_ DQ.C) ≫ 𝟙 (𝟙_ DQ.C) ≫ 𝟙 (𝟙_ DQ.C)) ≫ φ =
    (𝟙 (𝟙_ DQ.C) ≫ 𝟙 (𝟙_ DQ.C) ≫ φ ≫ 𝟙 (𝟙_ DQ.C) ≫ 𝟙 (𝟙_ DQ.C)) ≫
      𝟙 (𝟙_ DQ.C) ≫ 𝟙 (𝟙_ DQ.C) ≫ 𝟙 (𝟙_ DQ.C)
  simp only [Category.comp_id, Category.id_comp]

/-- `G` sends a `Q`-box on the empty sequence to the same box. -/
theorem StandardizationInverse.sends_boxQ (G : DQ.StandardizationInverse Dstd)
    (q : FractionRing 𝓡) : Sends G.functor G.objReflection (y := []) (z := []) (DQ.boxQ q)
      (G.boxQ q) :=
  (congrArg₂ (Sends G.functor G.objReflection (y := []) (z := []))
    (ctxOf_nil DQ.gens.obj (DQ.boxQ q)) (ctxOf_nil Dstd.obj (G.boxQ q))).mp (G.map_boxQ [] [] q)

/-- `G` sends the box of `f ∈ R` on the empty sequence to the box of `f` in `D^std`.
Catalogue: rt-con-quasi-inverse-functor-g-std. -/
theorem StandardizationInverse.map_box (G : DQ.StandardizationInverse Dstd) (f : 𝓡) :
    (G.objWord []).inv ≫ G.functor.map ((toKaroubi _).map (DQ.gens.box f)) ≫ (G.objWord []).hom =
      fun _ _ ↦ (Dstd.box f : 𝟙_ Dstd.C ⟶ 𝟙_ Dstd.C) := by
  refine Mat_.hom_ext _ _ fun e e' ↦ ?_
  have h := (G.matrix_eq (G.sends_boxQ (algebraMap _ _ f)) (dashed_nil _ e e')).1
  rw [DQ.boxQ_algebraMap, G.boxQ_algebraMap] at h
  exact h

/-- The matrix of the start dot `𝟙 → B_s`: the inclusion of the summand `𝟙` of `𝟙 ⊕ Q_s`.
Catalogue: rt-con-quasi-inverse-functor-g-std. -/
theorem StandardizationInverse.matrix_startDot (G : DQ.StandardizationInverse Dstd) (s : B)
    (e : Fin 0 → Bool) :
    G.matrix (x := []) (y := [s]) (DQ.gens.startDot s ≫ (ρ_ _).inv) e (fun _ ↦ false) =
        𝟙 (𝟙_ Dstd.C) ∧
      G.matrix (x := []) (y := [s]) (DQ.gens.startDot s ≫ (ρ_ _).inv) e (fun _ ↦ true) = 0 := by
  have h := G.matrix_eq (x := []) (y := [s]) (f := fun _ ↦ false) (e := e)
    (φ := DQ.gens.startDot s ≫ (ρ_ _).inv) (G.sends_boxQ 1) ?_
  · exact ⟨h.1.trans (map_one G.boxQ), h.2 _ fun hf ↦ Bool.noConfusion (congrFun hf 0)⟩
  · refine Karoubi.hom_ext _ _ ?_
    have h1 : (DQ.boxQ 1 : 𝟙_ DQ.C ⟶ 𝟙_ DQ.C) = 𝟙 _ := map_one DQ.boxQ
    change (𝟙 (𝟙_ DQ.C) ≫ 𝟙 (𝟙_ DQ.C) ≫ 𝟙 (𝟙_ DQ.C)) ≫ DQ.gens.startDot s ≫ (ρ_ _).inv =
      (𝟙 (𝟙_ DQ.C) ≫ 𝟙 (𝟙_ DQ.C) ≫ (DQ.boxQ 1 : 𝟙_ DQ.C ⟶ 𝟙_ DQ.C) ≫ 𝟙 (𝟙_ DQ.C) ≫
        𝟙 (𝟙_ DQ.C)) ≫ 𝟙 (𝟙_ DQ.C) ≫ 𝟙 (𝟙_ DQ.C) ≫ (λ_ (𝟙_ DQ.C)).inv ≫
          (DQ.gens.startDot s ⊗ₘ 𝟙 (𝟙_ DQ.C))
    rw [h1]
    monoidal

/-- The matrix of the end dot `B_s → 𝟙`: `α_s` on the summand `𝟙` and zero on `Q_s`.
Catalogue: rt-con-quasi-inverse-functor-g-std. -/
theorem StandardizationInverse.matrix_endDot (G : DQ.StandardizationInverse Dstd) (s : B)
    (e : Fin 0 → Bool) (ha : IsUnit (algebraMap 𝓡 𝓠 (SymmetricAlgebra.ι k _ (P.root s)))) :
    G.matrix (x := [s]) (y := []) ((ρ_ _).hom ≫ DQ.gens.endDot s) (fun _ ↦ false) e =
        Dstd.box (SymmetricAlgebra.ι k _ (P.root s)) ∧
      G.matrix (x := [s]) (y := []) ((ρ_ _).hom ≫ DQ.gens.endDot s) (fun _ ↦ true) e = 0 := by
  constructor
  · have h := G.matrix_eq (x := [s]) (y := []) (e := fun _ ↦ false) (f := e)
      (φ := (ρ_ _).hom ≫ DQ.gens.endDot s)
      (G.sends_boxQ (algebraMap _ _ (SymmetricAlgebra.ι k _ (P.root s)))) ?_
    · exact h.1.trans (G.boxQ_algebraMap _)
    · refine Karoubi.hom_ext _ _ ?_
      have h1 : (DQ.boxQ (algebraMap _ _ (SymmetricAlgebra.ι k _ (P.root s))) : 𝟙_ DQ.C ⟶ 𝟙_ DQ.C) =
          DQ.gens.startDot s ≫ DQ.gens.endDot s :=
        (DQ.boxQ_algebraMap _).trans (DQ.barbell s).symm
      change (𝟙 (𝟙_ DQ.C) ≫ 𝟙 (𝟙_ DQ.C) ≫ (λ_ (𝟙_ DQ.C)).inv ≫
        (DQ.gens.startDot s ⊗ₘ 𝟙 (𝟙_ DQ.C))) ≫ (ρ_ _).hom ≫ DQ.gens.endDot s =
        (𝟙 (𝟙_ DQ.C) ≫ 𝟙 (𝟙_ DQ.C) ≫ (DQ.boxQ (algebraMap _ _ (SymmetricAlgebra.ι k _ (P.root s))) :
          𝟙_ DQ.C ⟶ 𝟙_ DQ.C) ≫ 𝟙 (𝟙_ DQ.C) ≫ 𝟙 (𝟙_ DQ.C)) ≫
            𝟙 (𝟙_ DQ.C) ≫ 𝟙 (𝟙_ DQ.C) ≫ 𝟙 (𝟙_ DQ.C)
      rw [h1]
      monoidal
  · have h : inclusion DQ [s] (fun _ ↦ true) ≫ (toKaroubi _).map
        (show DQ.word [s] ⟶ DQ.word [] from (ρ_ _).hom ≫ DQ.gens.endDot s) = 0 := by
      refine Karoubi.hom_ext _ _ ?_
      have h0 : DQ.idem s true ≫ DQ.gens.endDot s = 0 := by
        simp only [idem, cond_true, Preadditive.sub_comp, Category.id_comp, Category.assoc]
        rw [DQ.barbell, ← DQ.boxQ_algebraMap, ← End.mul_def, ← map_mul, Ring.mul_inverse_cancel _ ha,
          map_one, End.one_def, Category.comp_id, sub_self]
      change ((DQ.idem s true ⊗ₘ 𝟙 (𝟙_ DQ.C)) ≫ 𝟙 _ ≫ DQ.gens.obj s ◁ 𝟙 (𝟙_ DQ.C)) ≫
        (ρ_ _).hom ≫ DQ.gens.endDot s = 0
      have h2 : ((DQ.idem s true ⊗ₘ 𝟙 (𝟙_ DQ.C)) ≫ 𝟙 _ ≫ DQ.gens.obj s ◁ 𝟙 (𝟙_ DQ.C)) ≫
          (ρ_ _).hom ≫ DQ.gens.endDot s = (ρ_ _).hom ≫ DQ.idem s true ≫ DQ.gens.endDot s := by
        monoidal
      rw [h2, h0, Limits.comp_zero]
    rw [G.matrix_apply, h, G.functor.map_zero, Limits.zero_comp, Limits.comp_zero]
    rfl

end LocalizedDiagrammaticCategory

open RT.Witnesses.RepresentationTheory.Soergel.Diagrammatic.Karoubi in
/-- For the Coxeter group `A₁` and its realization on `ℚ` the functor `G` exists. There `D_Q` is a
category of matrices over `ℚ(T)`, and `D_Q^std` is a category of scalars, split by the sign.
Catalogue: rt-con-quasi-inverse-functor-g-std. -/
theorem nonempty_standardizationInverse_A1 :
    Nonempty (QA1.locA1.StandardizationInverse stdA1) :=
  ⟨ComplementaryLemmas.Standardization.A1.standardizationInverse⟩

end CoxeterMatrix.Realization
