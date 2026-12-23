import Canon.Soergel.TrigradedComplex
import Mathlib.Algebra.Homology.HomotopyCategory.Shift
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FreeModule.Int

/-!
# Tests for triply graded complexes

* Two-term examples over any ring, with the complex `2 : ℤ → ℤ` as the example over the integers:
  its second term has a cycle that is no boundary, of which the double is one.
* The consequences of the grading and of the square of the differential being zero.
* A triply graded complex is a family of Mathlib's cochain complexes indexed by the first two
  degrees: both passages and the two composites.
* The shift `Q^i A^l T^m`, whose differential is `(-1)^m` times the old one and which is Mathlib's
  shift of cochain complexes; the ranks of the parts move with it.
* Over the integers the data are a graded abelian group with an additive differential.  A
  bigraded complex is a triply graded one whose second degree is zero.
-/

namespace Soergel.TrigradedComplexSanity

noncomputable section

open Soergel CategoryTheory DirectSum

variable {k : Type} [CommRing k]

/-- The ring, placed in tridegree `t₀`. -/
def linePiece (t₀ t : ℤ × ℤ × ℤ) : Submodule k k :=
  if t = t₀ then ⊤ else ⊥

theorem linePiece_self (t₀ : ℤ × ℤ × ℤ) : (linePiece t₀ t₀ : Submodule k k) = ⊤ :=
  if_pos rfl

theorem linePiece_of_ne {t₀ t : ℤ × ℤ × ℤ} (h : t ≠ t₀) : (linePiece t₀ t : Submodule k k) = ⊥ :=
  if_neg h

theorem isInternal_linePiece (t₀ : ℤ × ℤ × ℤ) :
    DirectSum.IsInternal fun t => (linePiece t₀ t : Submodule k k) := by
  refine Internal.isInternal_of_proj _ (eq_top_iff.mpr ?_)
    (fun t => if t = t₀ then LinearMap.id else 0) (fun t v hv => ?_) (fun t t' hne v hv => ?_)
  · exact le_trans (linePiece_self t₀).ge (le_iSup (fun t => (linePiece t₀ t : Submodule k k)) t₀)
  · by_cases h : t = t₀
    · rw [if_pos h]
      rfl
    · rw [if_neg h]
      exact ((Submodule.mem_bot k).mp ((linePiece_of_ne h).le hv)).symm
  · by_cases h : t = t₀
    · rw [(Submodule.mem_bot k).mp ((linePiece_of_ne fun h' => hne (h.trans h'.symm)).le hv),
        map_zero]
    · rw [if_neg h]
      rfl

/-- The part of a given tridegree of the two-term complex. -/
def intervalPiece (t : ℤ × ℤ × ℤ) : Submodule k (k × k) :=
  (linePiece (0, 0, 0) t).prod (linePiece (0, 0, 1) t)

theorem isInternal_intervalPiece :
    DirectSum.IsInternal fun t => (intervalPiece t : Submodule k (k × k)) :=
  Internal.isInternal_prod _ _ (isInternal_linePiece _) (isInternal_linePiece _)

/-- The identity from the ring in tridegree `(0, 0, 0)` to the ring in tridegree `(0, 0, 1)`. -/
abbrev interval : TrigradedComplex k where
  carrier := k × k
  piece a j b := intervalPiece (a, j, b)
  isInternal := isInternal_intervalPiece
  d := LinearMap.inr k k k ∘ₗ LinearMap.fst k k k
  d_mem := fun a j b (z : k × k) (hz : z ∈ (linePiece (0, 0, 0) (a, j, b)).prod
      (linePiece (0, 0, 1) (a, j, b))) => by
    change ((0 : k), z.1) ∈ (linePiece (0, 0, 0) (a, j, b + 1)).prod (linePiece (0, 0, 1) (a, j, b + 1))
    refine Submodule.mem_prod.mpr ⟨zero_mem _, ?_⟩
    by_cases h : (a, j, b) = (0, 0, 0)
    · obtain ⟨rfl, rfl, rfl⟩ : a = 0 ∧ j = 0 ∧ b = 0 :=
        ⟨congrArg Prod.fst h, congrArg (fun t => t.2.1) h, congrArg (fun t => t.2.2) h⟩
      exact (linePiece_self (k := k) (0, 0, 1)).ge Submodule.mem_top
    · have h0 := (linePiece_of_ne h).le (Submodule.mem_prod.mp hz).1
      rw [Submodule.mem_bot] at h0
      change z.1 ∈ _
      rw [h0]
      exact zero_mem _
  d_mul_d := LinearMap.ext fun _ => rfl

/-- There is a complex whose differential takes a nonzero element of tridegree `(0, 0, 0)` to a
nonzero element of tridegree `(0, 0, 1)`. -/
theorem exists_d_ne_zero [Nontrivial k] :
    ∃ C : TrigradedComplex k, ∃ z ∈ C.piece 0 0 0, C.d z ≠ 0 ∧ C.d z ∈ C.piece 0 0 1 :=
  ⟨interval, ((1, 0) : k × k),
    Submodule.mem_prod.mpr ⟨(linePiece_self (k := k) _).ge Submodule.mem_top, zero_mem _⟩,
    fun h => one_ne_zero (α := k) (congrArg Prod.snd h),
    Submodule.mem_prod.mpr ⟨zero_mem _, (linePiece_self (k := k) _).ge Submodule.mem_top⟩⟩

/-- In the two-term example the parts of the other tridegrees vanish. -/
theorem interval_piece_eq_bot {a j b : ℤ} (h : (a, j, b) ≠ (0, 0, 0))
    (h' : (a, j, b) ≠ (0, 0, 1)) : (interval (k := k)).piece a j b = ⊥ := by
  change Submodule.prod _ _ = _
  rw [linePiece_of_ne h, linePiece_of_ne h', Submodule.prod_bot]

/-- An element that lies in the parts of two different tridegrees is zero. -/
theorem eq_zero_of_mem_two (C : TrigradedComplex k) {a j b a' j' b' : ℤ}
    (h : (a, j, b) ≠ (a', j', b')) {z : C} (hz : z ∈ C.piece a j b)
    (hz' : z ∈ C.piece a' j' b') : z = 0 :=
  Submodule.disjoint_def.mp (C.isInternal.submodule_iSupIndep.pairwiseDisjoint h) z hz hz'

/-- A complex concentrated in one value of the third degree has differential zero. -/
theorem d_eq_zero_of_concentrated (C : TrigradedComplex k) (b₀ : ℤ)
    (h : ∀ a j b, b ≠ b₀ → C.piece a j b = ⊥) : C.d = 0 := by
  refine Internal.ext_of_isInternal _ C.isInternal fun t z hz => ?_
  by_cases hb : t.2.2 = b₀
  · have hm := C.d_mem _ _ _ z hz
    rw [h t.1 t.2.1 (t.2.2 + 1) (by omega), Submodule.mem_bot] at hm
    exact hm
  · rw [h t.1 t.2.1 t.2.2 hb, Submodule.mem_bot] at hz
    rw [hz, map_zero, map_zero]

/-- The image of the differential consists of cycles. -/
theorem range_le_ker (C : TrigradedComplex k) : LinearMap.range C.d ≤ LinearMap.ker C.d :=
  LinearMap.range_le_ker_iff.mpr C.d_mul_d

/-- In fixed first two degrees the parts form a cochain complex in the sense of Mathlib. -/
def cochainComplex (C : TrigradedComplex k) (a j : ℤ) : CochainComplex (ModuleCat k) ℤ :=
  CochainComplex.of (fun b => ModuleCat.of k (C.piece a j b))
    (fun b => ModuleCat.ofHom (C.d.restrict (C.d_mem a j b)))
    (fun _ => ModuleCat.hom_ext (LinearMap.ext fun z => Subtype.ext
      (LinearMap.congr_fun C.d_mul_d z.1)))

/-- The inclusion of the `b`-th term of the cochain complex in first two degrees `(a, j)`. -/
def termIncl (C : TrigradedComplex k) (a j b : ℤ) : (cochainComplex C a j).X b →ₗ[k] C :=
  (C.piece a j b).subtype

theorem termIncl_injective (C : TrigradedComplex k) (a j b : ℤ) :
    Function.Injective (termIncl C a j b) :=
  Subtype.val_injective

/-- The terms of the cochain complex in first two degrees `(a, j)` are the parts of the tridegrees
`(a, j, b)`, and its differential is the differential. -/
theorem cochainComplex_d_apply (C : TrigradedComplex k) (a j b b' : ℤ) (hb : b + 1 = b')
    (z : (cochainComplex C a j).X b) :
    LinearMap.range (termIncl C a j b) = C.piece a j b ∧
      termIncl C a j b' (((cochainComplex C a j).d b b').hom z) = C.d (termIncl C a j b z) := by
  subst hb
  refine ⟨Submodule.range_subtype _, ?_⟩
  simp [termIncl, cochainComplex]
  rfl

/-! ### Families of cochain complexes -/

/-- The carrier of the triply graded complex of a family of cochain complexes. -/
abbrev Family (K : ℤ → ℤ → CochainComplex (ModuleCat.{0} k) ℤ) : Type :=
  ⨁ t : ℤ × ℤ × ℤ, (K t.1 t.2.1).X t.2.2

/-- The inclusion of the `b`-th term of the complex of index `(a, j)`. -/
abbrev incl (K : ℤ → ℤ → CochainComplex (ModuleCat.{0} k) ℤ) (a j b : ℤ) :
    (K a j).X b →ₗ[k] Family K :=
  DirectSum.lof k (ℤ × ℤ × ℤ) (fun t => (K t.1 t.2.1).X t.2.2) (a, j, b)

/-- The differential of a family of cochain complexes on their direct sum. -/
def familyD (K : ℤ → ℤ → CochainComplex (ModuleCat.{0} k) ℤ) : Module.End k (Family K) :=
  DirectSum.toModule k _ _ fun t =>
    incl K t.1 t.2.1 (t.2.2 + 1) ∘ₗ ((K t.1 t.2.1).d t.2.2 (t.2.2 + 1)).hom

theorem familyD_incl (K : ℤ → ℤ → CochainComplex (ModuleCat.{0} k) ℤ) (a j b : ℤ)
    (x : (K a j).X b) :
    familyD K (incl K a j b x) = incl K a j (b + 1) (((K a j).d b (b + 1)).hom x) :=
  DirectSum.toModule_lof k (M := fun t : ℤ × ℤ × ℤ => (K t.1 t.2.1).X t.2.2) (a, j, b) x

theorem isInternal_range_incl (K : ℤ → ℤ → CochainComplex (ModuleCat.{0} k) ℤ) :
    DirectSum.IsInternal fun t : ℤ × ℤ × ℤ => LinearMap.range (incl K t.1 t.2.1 t.2.2) := by
  classical
  refine Internal.isInternal_of_proj _ ?_
    (fun t => incl K t.1 t.2.1 t.2.2 ∘ₗ
      DirectSum.component k _ (fun t : ℤ × ℤ × ℤ => (K t.1 t.2.1).X t.2.2) t) ?_ ?_
  · rw [eq_top_iff]
    rintro x -
    induction x using DirectSum.induction_on with
    | zero => exact zero_mem _
    | of t y => exact Submodule.mem_iSup_of_mem t ⟨y, rfl⟩
    | add u v hu hv => exact add_mem hu hv
  · rintro ⟨a, j, b⟩ _ ⟨y, rfl⟩
    simp [incl]
  · rintro ⟨a, j, b⟩ ⟨a', j', b'⟩ h _ ⟨y, rfl⟩
    change incl K a j b (DirectSum.component k _ (fun t : ℤ × ℤ × ℤ => (K t.1 t.2.1).X t.2.2)
      (a, j, b) (DirectSum.lof k _ (fun t : ℤ × ℤ × ℤ => (K t.1 t.2.1).X t.2.2) (a', j', b') y)) = 0
    rw [DirectSum.component.of, dif_neg (Ne.symm h), map_zero]

/-- The triply graded complex of a family of cochain complexes. -/
abbrev ofFamily (K : ℤ → ℤ → CochainComplex (ModuleCat.{0} k) ℤ) : TrigradedComplex k where
  carrier := Family K
  piece a j b := LinearMap.range (incl K a j b)
  isInternal := isInternal_range_incl K
  d := familyD K
  d_mem := by
    rintro a j b _ ⟨x, rfl⟩
    exact ⟨_, (familyD_incl K a j b x).symm⟩
  d_mul_d := DirectSum.linearMap_ext k fun t => LinearMap.ext fun x => by
    change familyD K (familyD K (incl K t.1 t.2.1 t.2.2 x)) = 0
    rw [familyD_incl, familyD_incl, ← ModuleCat.comp_apply, HomologicalComplex.d_comp_d]
    exact map_zero _

/-- The cochain complexes of the triply graded complex of a family are those of the family. -/
theorem nonempty_cochainComplex_ofFamily_iso (K : ℤ → ℤ → CochainComplex (ModuleCat.{0} k) ℤ)
    (a j : ℤ) : Nonempty (cochainComplex (ofFamily K) a j ≅ K a j) := by
  classical
  refine ⟨(HomologicalComplex.Hom.isoOfComponents (fun b => (LinearEquiv.ofInjective (incl K a j b)
    (DirectSum.of_injective (β := fun t : ℤ × ℤ × ℤ => (K t.1 t.2.1).X t.2.2)
      (a, j, b))).toModuleIso) ?_).symm⟩
  rintro b _ rfl
  ext x
  exact termIncl_injective _ a j (b + 1)
    ((cochainComplex_d_apply (ofFamily K) a j b _ rfl _).2.trans (familyD_incl K a j b x))

/-- A triply graded complex is that of the family of its cochain complexes: a linear isomorphism
carries part onto part and commutes with the differentials. -/
theorem exists_equiv_ofFamily_cochainComplex (C : TrigradedComplex k) :
    ∃ e : Family (cochainComplex C) ≃ₗ[k] C,
      (∀ x, e ((ofFamily (cochainComplex C)).d x) = C.d (e x)) ∧
        ∀ a j b, ((ofFamily (cochainComplex C)).piece a j b).map e.toLinearMap = C.piece a j b := by
  classical
  let e : Family (cochainComplex C) ≃ₗ[k] C :=
    LinearEquiv.ofBijective
      (DirectSum.coeLinearMap fun t : ℤ × ℤ × ℤ => C.piece t.1 t.2.1 t.2.2) C.isInternal
  have he : ∀ a j b (x : C.piece a j b), e (incl (cochainComplex C) a j b x) = x.1 :=
    fun a j b x => DirectSum.coeLinearMap_of (fun t : ℤ × ℤ × ℤ => C.piece t.1 t.2.1 t.2.2)
      (a, j, b) x
  refine ⟨e, fun x => ?_, fun a j b => ?_⟩
  · induction x using DirectSum.induction_on with
    | zero => simp
    | of t y =>
      obtain ⟨a, j, b⟩ := t
      change e (familyD _ (incl (cochainComplex C) a j b y)) = C.d (e (incl _ a j b y))
      rw [familyD_incl]
      exact (he _ _ _ _).trans ((cochainComplex_d_apply C a j b _ rfl y).2.trans
        (congrArg C.d (he a j b y).symm))
    | add u v hu hv => simp [hu, hv]
  · ext z
    refine ⟨?_, fun hz => ⟨_, ⟨⟨z, hz⟩, rfl⟩, he a j b ⟨z, hz⟩⟩⟩
    rintro ⟨_, ⟨y, rfl⟩, rfl⟩
    exact (he a j b y).symm ▸ y.2

/-! ### Shifts -/

/-- The equivalence that moves tridegrees back by `(i, l, m)`. -/
def degreeShift (i l m : ℤ) : ℤ × ℤ × ℤ ≃ ℤ × ℤ × ℤ where
  toFun t := (t.1 - i, t.2.1 - l, t.2.2 - m)
  invFun t := (t.1 + i, t.2.1 + l, t.2.2 + m)
  left_inv t := by simp
  right_inv t := by simp

theorem isInternal_degreeShift (C : TrigradedComplex k) (i l m : ℤ) :
    DirectSum.IsInternal fun t : ℤ × ℤ × ℤ => C.piece (t.1 - i) (t.2.1 - l) (t.2.2 - m) := by
  let g : ℤ × ℤ × ℤ → Submodule k C := fun t => C.piece t.1 t.2.1 t.2.2
  change DirectSum.IsInternal (g ∘ degreeShift i l m)
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (C.isInternal.submodule_iSupIndep.comp (degreeShift i l m).injective) ?_
  exact ((degreeShift i l m).iSup_comp (g := g)).trans C.isInternal.submodule_iSup_eq_top

/-- The shift `Q^i A^l T^m`: the part of tridegree `t` is the old part of tridegree `t - (i, l, m)`
and the differential is multiplied by `(-1)^m`. -/
abbrev shift (C : TrigradedComplex k) (i l m : ℤ) : TrigradedComplex k where
  carrier := C
  piece a j b := C.piece (a - i) (j - l) (b - m)
  isInternal := isInternal_degreeShift C i l m
  d := m.negOnePow • C.d
  d_mem a j b z hz := by
    rw [show b + 1 - m = b - m + 1 by omega]
    rw [Units.smul_def, LinearMap.smul_apply]
    exact zsmul_mem (C.d_mem _ _ _ z hz) _
  d_mul_d := by
    rw [smul_mul_smul_comm, C.d_mul_d, smul_zero]

/-- The shift by `T` changes the sign of the differential, and those by `Q` and `A` do not. -/
theorem shift_d (C : TrigradedComplex k) (z : C) :
    (shift C 0 0 1).d z = -C.d z ∧ (shift C 1 0 0).d z = C.d z ∧ (shift C 0 1 0).d z = C.d z := by
  simp [shift, Units.smul_def]

/-- The shift by `T^m` is Mathlib's shift by `-m` of the cochain complexes, sign included. -/
theorem nonempty_cochainComplex_shift_iso (C : TrigradedComplex k) (a j m : ℤ) :
    Nonempty (cochainComplex (shift C 0 0 m) a j ≅ (cochainComplex C a j)⟦-m⟧) := by
  refine ⟨HomologicalComplex.Hom.isoOfComponents (fun b => (LinearEquiv.ofEq
    (C.piece (a - 0) (j - 0) (b - m)) (C.piece a j (b + -m))
    (by simp [sub_eq_add_neg])).toModuleIso) ?_⟩
  rintro b _ rfl
  ext x
  refine termIncl_injective C a j (b + 1 + -m) ?_
  have hl := (cochainComplex_d_apply C a j (b + -m) (b + 1 + -m) (by omega)
    ⟨x.1, by simpa [sub_eq_add_neg] using x.2⟩).2
  have hr := (cochainComplex_d_apply (shift C 0 0 m) a j b _ rfl x).2
  refine Eq.trans ?_ hr.symm
  change termIncl C a j _ (((-m).negOnePow : ℤ) • _) = _
  rw [map_zsmul, Int.negOnePow_neg]
  exact congrArg ((m.negOnePow : ℤ) • ·) hl

/-! ### Over the integers -/

/-- An abelian group with subgroups indexed by three integers whose sum is direct and everything,
and an additive map of square zero raising the third index, is a complex over `ℤ`. -/
abbrev ofAddSubgroups {M : Type} [AddCommGroup M] (G : ℤ → ℤ → ℤ → AddSubgroup M)
    (hG : DirectSum.IsInternal fun t : ℤ × ℤ × ℤ => G t.1 t.2.1 t.2.2) (δ : M →+ M)
    (hδ : ∀ a j b, ∀ x ∈ G a j b, δ x ∈ G a j (b + 1)) (hδδ : ∀ x, δ (δ x) = 0) :
    TrigradedComplex ℤ where
  carrier := M
  piece a j b := (G a j b).toIntSubmodule
  isInternal := hG
  d := δ.toIntLinearMap
  d_mem := hδ
  d_mul_d := LinearMap.ext hδδ

/-- Over `ℤ` the scalar action is the multiple in the abelian group, so that parts are subgroups
and the differential is any additive map. -/
theorem int_smul_eq (C : TrigradedComplex ℤ) :
    C.module = AddCommGroup.toIntModule C.carrier :=
  Subsingleton.elim _ _

/-- The multiplication by `c` from the ring in tridegree `(0, 0, 0)` to `(0, 0, 1)`. -/
abbrev twoTerm (c : k) : TrigradedComplex k where
  carrier := k × k
  piece a j b := intervalPiece (a, j, b)
  isInternal := isInternal_intervalPiece
  d := c • (interval (k := k)).d
  d_mem a j b z hz := Submodule.smul_mem _ c ((interval (k := k)).d_mem a j b z hz)
  d_mul_d := by rw [smul_mul_smul_comm, (interval (k := k)).d_mul_d, smul_zero]

/-- The complex `2 : ℤ → ℤ`: the differential is injective on the first term, and in the second
term `1` is a cycle and no boundary while `2` is a boundary. -/
theorem twoTerm_two :
    (∀ z ∈ (twoTerm (2 : ℤ)).piece 0 0 0, (twoTerm (2 : ℤ)).d z = 0 → z = 0) ∧
      (twoTerm (2 : ℤ)).d ((0, 1) : ℤ × ℤ) = 0 ∧
      (((0, 1) : ℤ × ℤ) ∉ LinearMap.range (twoTerm (2 : ℤ)).d) ∧
      ((0, 2) : ℤ × ℤ) ∈ LinearMap.range (twoTerm (2 : ℤ)).d := by
  refine ⟨?_, by simp [twoTerm, interval], ?_, ⟨((1, 0) : ℤ × ℤ), by simp [twoTerm, interval]⟩⟩
  · rintro ⟨u, v⟩ hz h
    have hv : v = 0 := by
      have h2 := (Submodule.mem_prod.mp hz).2
      rwa [linePiece_of_ne (by decide), Submodule.mem_bot] at h2
    have hu : u = 0 := by simpa [twoTerm, interval] using h
    exact Prod.ext hu hv
  · rintro ⟨⟨u, v⟩, h⟩
    have : (2 : ℤ) * u = 1 := by simpa [twoTerm, interval] using congrArg Prod.snd h
    omega

/-- The rank of a part: the coefficient of `Q^a A^j T^b` in the graded rank. -/
abbrev rank (C : TrigradedComplex k) (a j b : ℤ) : ℕ := Module.finrank k (C.piece a j b)

/-- The graded rank of `Q^i A^l T^m (ℤ → ℤ)` is `Q^i A^l T^m (1 + T)`. -/
theorem rank_shift_twoTerm (i l m a j b : ℤ) :
    rank (shift (twoTerm (2 : ℤ)) i l m) a j b =
      if (a, j, b) = (i, l, m) ∨ (a, j, b) = (i, l, m + 1) then 1 else 0 := by
  change Module.finrank ℤ ((linePiece (0, 0, 0) (a - i, j - l, b - m) : Submodule ℤ ℤ).prod
    (linePiece (0, 0, 1) (a - i, j - l, b - m))) = _
  have hrk : ∀ (p q : Submodule ℤ ℤ), Module.finrank ℤ (p.prod q) =
      Module.finrank ℤ p + Module.finrank ℤ q := fun p q => by
    let e : p.prod q ≃ₗ[ℤ] p × q :=
      { toFun := fun x => (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
        invFun := fun x => ⟨(x.1.1, x.2.1), x.1.2, x.2.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    rw [e.finrank_eq, Module.finrank_prod]
  have hline : ∀ t₀ t : ℤ × ℤ × ℤ,
      Module.finrank ℤ (linePiece t₀ t : Submodule ℤ ℤ) = if t = t₀ then 1 else 0 := by
    intro t₀ t
    by_cases h : t = t₀
    · rw [if_pos h, h, linePiece_self, finrank_top, Module.finrank_self]
    · rw [if_neg h, linePiece_of_ne h, finrank_bot]
  rw [hrk, hline, hline]
  simp only [Prod.mk.injEq]
  split_ifs <;> omega

/-- A bigraded complex is a triply graded one supported where the second degree is zero. -/
theorem bigraded (K : ℤ → CochainComplex (ModuleCat.{0} k) ℤ) :
    let C := ofFamily fun a j =>
      if j = 0 then K a else HomologicalComplex.zero
    (∀ a, Nonempty (cochainComplex C a 0 ≅ K a)) ∧ ∀ a j b, j ≠ 0 → C.piece a j b = ⊥ := by
  refine ⟨fun a => ?_, fun a j b hj => ?_⟩
  · obtain ⟨e⟩ := nonempty_cochainComplex_ofFamily_iso
      (fun a j => if j = 0 then K a else HomologicalComplex.zero) a 0
    exact ⟨e ≪≫ eqToIso (if_pos rfl)⟩
  · refine LinearMap.range_eq_bot.mpr (LinearMap.ext fun x => ?_)
    have : Subsingleton (((fun a j => if j = 0 then K a else HomologicalComplex.zero) a j).X b) := by
      simp only [if_neg hj]
      exact ModuleCat.subsingleton_of_isZero (Limits.isZero_zero _)
    rw [Subsingleton.elim x 0, map_zero, LinearMap.zero_apply]

end

end Soergel.TrigradedComplexSanity
