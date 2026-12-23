/-
Correspondences of marked curves.
-/
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.MarkedCurve
import Canon.DefectTQFT.Orbifold.Proofs.Family.Transport

/-!
# Correspondences of marked curves

Two marked curves correspond along a map of their curves when their triangulations do, by a
bijection of the vertices which need not respect the orders, and the components and marked vertices
go along.  The regroupings, exchanges and empty summands of sums of marked curves are such
correspondences.

## Main definitions

* `DefectTQFT.EndIso.trans`, `EndIso.sum`, `EndIso.sumAssoc`, `EndIso.sumSwap`: correspondences of
  triangulations.
* `ShortProofs.TuraevViroExtended.Pieces.MarkedCurve.Correspondence`: the correspondences of
  marked curves, with `refl`, `trans`, `sum`, `sumAssoc`, `sumSwap`, `emptySum`, `sumEmpty`.
-/

open Set Function AbstractSimplicialComplex
open scoped Manifold ContDiff

noncomputable section

namespace DefectTQFT.EndIso

variable {X Y Z X' Y' : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [TopologicalSpace X'] [TopologicalSpace Y'] {T : TriangulationB X} {U : TriangulationB Y}
  {V : TriangulationB Z} {T' : TriangulationB X'} {U' : TriangulationB Y'}

/-- A bijection which carries simplices to simplices both ways gives a correspondence. -/
def ofEquiv {φ : X' → X} (e : Fin T'.numVertices ≃ Fin T.numVertices)
    (hf : ∀ s ∈ T'.faces, s.image e ∈ T.faces) (hb : ∀ s ∈ T.faces, s.image e.symm ∈ T'.faces)
    (h : ∀ (y : T'.complex.stdRealization) (y' : T.complex.stdRealization),
      (∀ v, (y' : Fin T.numVertices → ℝ) (e v) = (y : Fin T'.numVertices → ℝ) v) →
        T.toHomeomorph y' = φ (T'.toHomeomorph y)) : EndIso T' T φ where
  e := e
  mem_iff s := ⟨fun hs => by simpa [Finset.image_image] using hb _ hs, hf s⟩
  apply := h

/-- Correspondences compose. -/
def trans {φ : X → Y} {ψ : Y → Z} (a : EndIso T U φ) (b : EndIso U V ψ) :
    EndIso T V (ψ ∘ φ) where
  e := a.e.trans b.e
  mem_iff s := by
    rw [Equiv.coe_trans, ← Finset.image_image, b.mem_iff, a.mem_iff]
  apply y y'' h := by
    obtain ⟨z, hz⟩ := HQFT.StateSum.exists_extend_mem_stdRealization a.e.injective
      (fun s hs => (a.mem_iff s).2 hs) y
    have hzv : ∀ v, (z : _ → ℝ) (a.e v) = (y : _ → ℝ) v := fun v =>
      (congrFun hz _).trans (a.e.injective.extend_apply _ _ v)
    refine (b.apply z y'' fun w => ?_).trans (congrArg ψ (a.apply y z hzv))
    rw [← a.e.apply_symm_apply w, hzv]
    exact h _

/-- Correspondences add. -/
def sum {φ : X' → X} {ψ : Y' → Y} (a : EndIso T' T φ) (b : EndIso U' U ψ) :
    EndIso (T'.sum U') (T.sum U) (Sum.map φ ψ) where
  e :=
    { toFun := sumMap a.e b.e
      invFun := sumMap a.e.symm b.e.symm
      left_inv := fun v => by
        rcases exists_inlV_or_inrV v with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> simp [sumMap]
      right_inv := fun v => by
        rcases exists_inlV_or_inrV v with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> simp [sumMap] }
  mem_iff := image_sumMap_mem a.mem_iff b.mem_iff
  apply y y' h := by
    rcases exists_point_of_part y with ⟨p, hp⟩ | ⟨p, hp⟩
    · obtain ⟨z, hz⟩ := HQFT.StateSum.exists_extend_mem_stdRealization a.e.injective
        (fun s hs => (a.mem_iff s).2 hs) p
      have hzv : ∀ v, (z : _ → ℝ) (a.e v) = (p : _ → ℝ) v := fun v =>
        (congrFun hz _).trans (a.e.injective.extend_apply _ _ v)
      rw [sum_apply_inlV p y hp, sum_apply_inlV z y' fun w => ?_, a.apply p z hzv, Sum.map_inl]
      rw [← a.e.apply_symm_apply w, hzv, ← hp, ← h (inlV _)]
      simp [sumMap]
    · obtain ⟨z, hz⟩ := HQFT.StateSum.exists_extend_mem_stdRealization b.e.injective
        (fun s hs => (b.mem_iff s).2 hs) p
      have hzv : ∀ v, (z : _ → ℝ) (b.e v) = (p : _ → ℝ) v := fun v =>
        (congrFun hz _).trans (b.e.injective.extend_apply _ _ v)
      rw [sum_apply_inrV p y hp, sum_apply_inrV z y' fun w => ?_, b.apply p z hzv, Sum.map_inr]
      rw [← b.e.apply_symm_apply w, hzv, ← hp, ← h (inrV _)]
      simp [sumMap]

/-- A sum of correspondences on the first part. -/
@[simp]
theorem sum_e_inlV {φ : X' → X} {ψ : Y' → Y} (a : EndIso T' T φ) (b : EndIso U' U ψ)
    (i : Fin T'.numVertices) : (a.sum b).e (inlV i) = inlV (a.e i) := by
  simp [sum, sumMap]

/-- A sum of correspondences on the second part. -/
@[simp]
theorem sum_e_inrV {φ : X' → X} {ψ : Y' → Y} (a : EndIso T' T φ) (b : EndIso U' U ψ)
    (i : Fin U'.numVertices) : (a.sum b).e (inrV i) = inrV (b.e i) := by
  simp [sum, sumMap]

/-- The regrouping of three summands. -/
def sumAssoc (T : TriangulationB X) (U : TriangulationB Y) (V : TriangulationB Z) :
    EndIso ((T.sum U).sum V) (T.sum (U.sum V)) (Equiv.sumAssoc X Y Z) :=
  ofEquiv
    { toFun := sumCasesV (sumCasesV (fun a => inlV a) fun b => inrV (inlV b)) fun c =>
        inrV (inrV c)
      invFun := sumCasesV (fun a => inlV (inlV a)) (sumCasesV (fun b => inlV (inrV b)) fun c =>
        inrV c)
      left_inv := fun v => by
        rcases exists_inlV_or_inrV v with ⟨i, rfl⟩ | ⟨c, rfl⟩
        · rcases exists_inlV_or_inrV i with ⟨a, rfl⟩ | ⟨b, rfl⟩ <;> simp
        · simp
      right_inv := fun v => by
        rcases exists_inlV_or_inrV v with ⟨a, rfl⟩ | ⟨i, rfl⟩
        · simp
        · rcases exists_inlV_or_inrV i with ⟨b, rfl⟩ | ⟨c, rfl⟩ <;> simp }
    (fun s hs => by
      classical
      rcases mem_sum_faces.1 hs with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
      · rcases mem_sum_faces.1 ht with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
        · simpa [Finset.image_image, Function.comp_def] using
            (image_inlV_mem (T₁ := T) (T₂ := U.sum V)).2 hu
        · simpa [Finset.image_image, Function.comp_def] using
            (image_inrV_mem (T₁ := T) (T₂ := U.sum V)).2
              ((image_inlV_mem (T₁ := U) (T₂ := V)).2 hu)
      · simpa [Finset.image_image, Function.comp_def] using
          (image_inrV_mem (T₁ := T) (T₂ := U.sum V)).2
            ((image_inrV_mem (T₁ := U) (T₂ := V)).2 ht))
    (fun s hs => by
      classical
      rcases mem_sum_faces.1 hs with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
      · simpa [Finset.image_image, Function.comp_def] using
          (image_inlV_mem (T₁ := T.sum U) (T₂ := V)).2
            ((image_inlV_mem (T₁ := T) (T₂ := U)).2 ht)
      · rcases mem_sum_faces.1 ht with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
        · simpa [Finset.image_image, Function.comp_def] using
            (image_inlV_mem (T₁ := T.sum U) (T₂ := V)).2
              ((image_inrV_mem (T₁ := T) (T₂ := U)).2 hu)
        · simpa [Finset.image_image, Function.comp_def] using
            (image_inrV_mem (T₁ := T.sum U) (T₂ := V)).2 hu)
    fun y y' h => by
      classical
      rcases exists_point_of_part y with ⟨p, hp⟩ | ⟨c, hc⟩
      · rw [sum_apply_inlV p y hp]
        rcases exists_point_of_part p with ⟨a, ha⟩ | ⟨b, hb⟩
        · rw [sum_apply_inlV a p ha, sum_apply_inlV a y' fun v => ?_]
          · rfl
          · rw [← ha, ← hp, ← h (inlV (inlV v))]
            simp
        · obtain ⟨z, hz⟩ := HQFT.StateSum.exists_extend_mem_stdRealization
            (strictMono_inlV (T₁ := U) (T₂ := V)).injective
            (fun s hs => image_inlV_mem.2 hs) b
          have hzv : ∀ v, z.1 (inlV v) = b.1 v := fun v =>
            (congrFun hz _).trans (strictMono_inlV.injective.extend_apply _ _ v)
          rw [sum_apply_inrV b p hb, sum_apply_inrV z y' fun w => ?_, sum_apply_inlV b z hzv]
          · rfl
          · exact TriangulationB.apply_eq_of_comp_eq strictMono_inrV.injective
              strictMono_inlV.injective b z y' hzv (fun v => by
                rw [← hb, ← hp, ← h (inlV (inrV v))]
                simp) w
      · obtain ⟨z, hz⟩ := HQFT.StateSum.exists_extend_mem_stdRealization
          (strictMono_inrV (T₁ := U) (T₂ := V)).injective
          (fun s hs => image_inrV_mem.2 hs) c
        have hzv : ∀ v, z.1 (inrV v) = c.1 v := fun v =>
          (congrFun hz _).trans (strictMono_inrV.injective.extend_apply _ _ v)
        rw [sum_apply_inrV c y hc, sum_apply_inrV z y' fun w => ?_, sum_apply_inrV c z hzv]
        · rfl
        · exact TriangulationB.apply_eq_of_comp_eq strictMono_inrV.injective
            strictMono_inrV.injective c z y' hzv (fun v => by
              rw [← hc, ← h (inrV v)]
              simp) w

/-- The regrouping on the first summand. -/
@[simp]
theorem sumAssoc_e_inlV_inlV (i : Fin T.numVertices) :
    (sumAssoc T U V).e (inlV (inlV i)) = inlV i := by
  simp [sumAssoc, ofEquiv]

/-- The regrouping on the middle summand. -/
@[simp]
theorem sumAssoc_e_inlV_inrV (i : Fin U.numVertices) :
    (sumAssoc T U V).e (inlV (inrV i)) = inrV (inlV i) := by
  simp [sumAssoc, ofEquiv]

/-- The regrouping on the last summand. -/
@[simp]
theorem sumAssoc_e_inrV (i : Fin V.numVertices) :
    (sumAssoc T U V).e (inrV i) = inrV (inrV i) := by
  simp [sumAssoc, ofEquiv]

/-- The exchange of two summands. -/
def sumSwap (T : TriangulationB X) (U : TriangulationB Y) :
    EndIso (T.sum U) (U.sum T) Sum.swap :=
  ofEquiv (sumSwapEquiv T U)
    (fun s hs => by
      classical
      rcases mem_sum_faces.1 hs with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
      · simpa [Finset.image_image, Function.comp_def] using image_inrV_mem (T₁ := U).2 ht
      · simpa [Finset.image_image, Function.comp_def] using image_inlV_mem (T₂ := T).2 ht)
    (fun s hs => by
      classical
      have h : ⇑(sumSwapEquiv T U).symm = sumSwapEquiv U T := rfl
      rw [h]
      rcases mem_sum_faces.1 hs with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
      · simpa [Finset.image_image, Function.comp_def] using image_inrV_mem (T₁ := T).2 ht
      · simpa [Finset.image_image, Function.comp_def] using image_inlV_mem (T₂ := U).2 ht)
    fun y y' h => by
      rcases exists_point_of_part y with ⟨p, hp⟩ | ⟨p, hp⟩
      · rw [sum_apply_inlV p y hp, sum_apply_inrV p y' fun v => ?_]
        · rfl
        · rw [← hp, ← h (inlV v), sumSwapEquiv_inlV]
      · rw [sum_apply_inrV p y hp, sum_apply_inlV p y' fun v => ?_]
        · rfl
        · rw [← hp, ← h (inrV v), sumSwapEquiv_inrV]

/-- An empty first summand. -/
def emptySum [IsEmpty X] (T : TriangulationB X) (hT : T.numVertices = 0) (U : TriangulationB Y) :
    EndIso (T.sum U) U (Equiv.emptySum X Y) :=
  ofEquiv
    { toFun := sumCasesV (fun a => (Fin.cast hT a).elim0) id
      invFun := inrV
      left_inv := fun v => by
        rcases exists_inlV_or_inrV v with ⟨a, rfl⟩ | ⟨b, rfl⟩
        · exact (Fin.cast hT a).elim0
        · simp
      right_inv := fun v => by simp }
    (fun s hs => by
      classical
      rcases mem_sum_faces.1 hs with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
      · obtain ⟨a, -⟩ := T.nonempty_of_mem t ht
        exact (Fin.cast hT a).elim0
      · simpa [Finset.image_image, Function.comp_def] using ht)
    (fun s hs => image_inrV_mem.2 hs)
    fun y y' h => by
      rcases exists_point_of_part y with ⟨p, -⟩ | ⟨p, hp⟩
      · exact isEmptyElim (T.toHomeomorph p)
      · rw [sum_apply_inrV p y hp, show y' = p from Subtype.ext (funext fun v => ?_)]
        · rfl
        · rw [← hp, ← h (inrV v)]
          simp

/-- The correspondence which drops an empty first summand. -/
@[simp]
theorem emptySum_e_inrV [IsEmpty X] (hT : T.numVertices = 0) (i : Fin U.numVertices) :
    (emptySum T hT U).e (inrV i) = i := by
  simp [emptySum, ofEquiv]

/-- An empty second summand. -/
def sumEmpty [IsEmpty Y] (T : TriangulationB X) (U : TriangulationB Y) (hU : U.numVertices = 0) :
    EndIso (T.sum U) T (Equiv.sumEmpty X Y) :=
  ofEquiv
    { toFun := sumCasesV id fun a => (Fin.cast hU a).elim0
      invFun := inlV
      left_inv := fun v => by
        rcases exists_inlV_or_inrV v with ⟨a, rfl⟩ | ⟨b, rfl⟩
        · simp
        · exact (Fin.cast hU b).elim0
      right_inv := fun v => by simp }
    (fun s hs => by
      classical
      rcases mem_sum_faces.1 hs with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
      · simpa [Finset.image_image, Function.comp_def] using ht
      · obtain ⟨a, -⟩ := U.nonempty_of_mem t ht
        exact (Fin.cast hU a).elim0)
    (fun s hs => image_inlV_mem.2 hs)
    fun y y' h => by
      rcases exists_point_of_part y with ⟨p, hp⟩ | ⟨p, -⟩
      · rw [sum_apply_inlV p y hp, show y' = p from Subtype.ext (funext fun v => ?_)]
        · rfl
        · rw [← hp, ← h (inlV v)]
          simp
      · exact isEmptyElim (U.toHomeomorph p)

/-- The correspondence which drops an empty second summand. -/
@[simp]
theorem sumEmpty_e_inlV [IsEmpty Y] (hU : U.numVertices = 0) (i : Fin T.numVertices) :
    (sumEmpty T U hU).e (inlV i) = i := by
  simp [sumEmpty, ofEquiv]

end DefectTQFT.EndIso

namespace ShortProofs.TuraevViroExtended.Pieces.MarkedCurve

open BordismB DefectTQFT

variable {M M' M'' N N' P : BordismB.ClosedOrientedManifold 1}

/-- A correspondence of marked curves along a map: of the triangulations, the components and
the marked vertices. -/
structure Correspondence (A' : MarkedCurve M') (A : MarkedCurve M)
    (φ : M'.carrier → M.carrier) where
  /-- The correspondence of the triangulations. -/
  ends : EndIso A'.triangulation A.triangulation φ
  /-- The correspondence of the components. -/
  letters : A'.Letter ≃ A.Letter
  letter_eq : ∀ v, A.letter (ends.e v) = letters (A'.letter v)
  mark_eq : ∀ j, A.mark (letters j) = ends.e (A'.mark j)

namespace Correspondence

/-- A marked curve corresponds to itself. -/
def refl (A : MarkedCurve M) : Correspondence A A id where
  ends := EndIso.refl _ fun _ => rfl
  letters := Equiv.refl _
  letter_eq _ := rfl
  mark_eq _ := rfl

/-- Correspondences compose. -/
def trans {A : MarkedCurve M} {A' : MarkedCurve M'} {A'' : MarkedCurve M''}
    {φ : M'.carrier → M.carrier} {ψ : M''.carrier → M'.carrier} (a : Correspondence A'' A' ψ)
    (b : Correspondence A' A φ) : Correspondence A'' A (φ ∘ ψ) where
  ends := a.ends.trans b.ends
  letters := a.letters.trans b.letters
  letter_eq v := (b.letter_eq _).trans (congrArg b.letters (a.letter_eq v))
  mark_eq j := (b.mark_eq _).trans (congrArg b.ends.e (a.mark_eq j))

/-- Correspondences add. -/
def sum {A : MarkedCurve M} {A' : MarkedCurve M'} {B : MarkedCurve N} {B' : MarkedCurve N'}
    {φ : M'.carrier → M.carrier} {ψ : N'.carrier → N.carrier} (a : Correspondence A' A φ)
    (b : Correspondence B' B ψ) : Correspondence (A'.sum B') (A.sum B) (Sum.map φ ψ) where
  ends := a.ends.sum b.ends
  letters := a.letters.sumCongr b.letters
  letter_eq := by
    dsimp only [MarkedCurve.sum]
    intro v
    rcases exists_inlV_or_inrV v with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · erw [EndIso.sum_e_inlV, sumCasesV_inlV, sumCasesV_inlV]
      exact congrArg Sum.inl (a.letter_eq i)
    · erw [EndIso.sum_e_inrV, sumCasesV_inrV, sumCasesV_inrV]
      exact congrArg Sum.inr (b.letter_eq i)
  mark_eq := by
    dsimp only [MarkedCurve.sum]
    intro j
    rcases j with j | j
    · erw [EndIso.sum_e_inlV]
      exact congrArg inlV (a.mark_eq j)
    · erw [EndIso.sum_e_inrV]
      exact congrArg inrV (b.mark_eq j)

/-- The regrouping of three summands. -/
def sumAssoc (A : MarkedCurve M) (B : MarkedCurve N) (C : MarkedCurve P) :
    Correspondence ((A.sum B).sum C) (A.sum (B.sum C))
      (Equiv.sumAssoc M.carrier N.carrier P.carrier) where
  ends := EndIso.sumAssoc _ _ _
  letters := Equiv.sumAssoc _ _ _
  letter_eq := by
    dsimp only [MarkedCurve.sum]
    intro v
    rcases exists_inlV_or_inrV v with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · rcases exists_inlV_or_inrV i with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · erw [EndIso.sumAssoc_e_inlV_inlV, sumCasesV_inlV, sumCasesV_inlV, sumCasesV_inlV]
        rfl
      · erw [EndIso.sumAssoc_e_inlV_inrV, sumCasesV_inrV, sumCasesV_inlV, sumCasesV_inlV,
          sumCasesV_inrV]
        rfl
    · erw [EndIso.sumAssoc_e_inrV, sumCasesV_inrV, sumCasesV_inrV, sumCasesV_inrV]
      rfl
  mark_eq := by
    dsimp only [MarkedCurve.sum]
    intro j
    rcases j with (j | j) | j
    · exact (EndIso.sumAssoc_e_inlV_inlV _).symm
    · exact (EndIso.sumAssoc_e_inlV_inrV _).symm
    · exact (EndIso.sumAssoc_e_inrV _).symm

/-- The exchange of two summands. -/
def sumSwap (A : MarkedCurve M) (B : MarkedCurve N) :
    Correspondence (A.sum B) (B.sum A) Sum.swap where
  ends := EndIso.sumSwap _ _
  letters := Equiv.sumComm _ _
  letter_eq := by
    dsimp only [MarkedCurve.sum]
    intro v
    rcases exists_inlV_or_inrV v with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · erw [sumSwapEquiv_inlV, sumCasesV_inrV, sumCasesV_inlV]
      rfl
    · erw [sumSwapEquiv_inrV, sumCasesV_inlV, sumCasesV_inrV]
      rfl
  mark_eq := by
    dsimp only [MarkedCurve.sum]
    intro j
    rcases j with j | j
    · exact (sumSwapEquiv_inlV _).symm
    · exact (sumSwapEquiv_inrV _).symm

/-- The empty curve as first summand. -/
def emptySum (A : MarkedCurve M) :
    Correspondence (markedEmpty.sum A) A
      (Equiv.emptySum (BordismB.ClosedOrientedManifold.empty 1).carrier M.carrier) where
  ends := EndIso.emptySum _ rfl _
  letters := Equiv.emptySum PEmpty _
  letter_eq := by
    dsimp only [MarkedCurve.sum]
    intro v
    rcases exists_inlV_or_inrV v with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact i.elim0
    · erw [EndIso.emptySum_e_inrV, sumCasesV_inrV]
      rfl
  mark_eq := by
    dsimp only [MarkedCurve.sum]
    intro j
    rcases j with j | j
    · exact j.elim
    · exact (EndIso.emptySum_e_inrV _ _).symm

/-- The empty curve as second summand. -/
def sumEmpty (A : MarkedCurve M) :
    Correspondence (A.sum markedEmpty) A
      (Equiv.sumEmpty M.carrier (BordismB.ClosedOrientedManifold.empty 1).carrier) where
  ends := EndIso.sumEmpty _ _ rfl
  letters := Equiv.sumEmpty _ PEmpty
  letter_eq := by
    dsimp only [MarkedCurve.sum]
    intro v
    rcases exists_inlV_or_inrV v with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · erw [EndIso.sumEmpty_e_inlV, sumCasesV_inlV]
      rfl
    · exact i.elim0
  mark_eq := by
    dsimp only [MarkedCurve.sum]
    intro j
    rcases j with j | j
    · exact (EndIso.sumEmpty_e_inlV _ _).symm
    · exact j.elim

end Correspondence

end ShortProofs.TuraevViroExtended.Pieces.MarkedCurve

end
