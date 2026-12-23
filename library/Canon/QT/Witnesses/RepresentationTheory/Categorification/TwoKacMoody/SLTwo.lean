import Canon.RepresentationTheory.Categorification.TwoKacMoody.SLTwo
import Canon.RepresentationTheory.Categorification.TwoKacMoody.SLTwo.Sanity
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Preadditive.Schur
import Mathlib.CategoryTheory.Adjunction.Evaluation

noncomputable section

open CategoryTheory Limits CategoryTheory.Abelian

namespace QT.Witnesses.RepresentationTheory.Categorification.TwoKacMoody.SLTwo

open TwoKacMoody.SlTwo ZeroObject

/-- Finite-dimensional complex vector spaces. -/
abbrev Blk := FGModuleCat.{0} ℂ

/-- Pairs `(V_{-1}, V_1)` of finite-dimensional spaces: `false ↦ V_{-1}`, `true ↦ V_1`. -/
abbrev Nat2 := Discrete Bool ⥤ Blk

example : Abelian Nat2 := inferInstance
example : Linear ℂ Nat2 := inferInstance

/-- The pair `(x, y)` as a function on `Bool`. -/
def pick (x y : Blk) : Bool → Blk
  | false => x
  | true => y

theorem isZero_zero' : IsZero (0 : Blk) := isZero_zero _

theorem hom_ext2 {M N : Nat2} {f g : M ⟶ N} (h0 : f.app ⟨false⟩ = g.app ⟨false⟩)
    (h1 : f.app ⟨true⟩ = g.app ⟨true⟩) : f = g :=
  NatTrans.ext (funext fun ⟨b⟩ => by cases b; exacts [h0, h1])

/-- `X ↦ (0, X)`. -/
def inT : Blk ⥤ Nat2 where
  obj X := Discrete.functor (pick 0 X)
  map f := Discrete.natTrans fun
    | ⟨false⟩ => (0 : (0 : Blk) ⟶ 0)
    | ⟨true⟩ => f
  map_id _ := hom_ext2 (isZero_zero'.eq_of_src _ _) rfl
  map_comp _ _ := hom_ext2 (isZero_zero'.eq_of_src _ _) rfl

/-- `X ↦ (X, 0)`. -/
def inF : Blk ⥤ Nat2 where
  obj X := Discrete.functor (pick X 0)
  map f := Discrete.natTrans fun
    | ⟨false⟩ => f
    | ⟨true⟩ => (0 : (0 : Blk) ⟶ 0)
  map_id _ := hom_ext2 rfl (isZero_zero'.eq_of_src _ _)
  map_comp _ _ := hom_ext2 rfl (isZero_zero'.eq_of_src _ _)

/-- `V_{-1}`. -/
abbrev evF : Nat2 ⥤ Blk := (evaluation _ _).obj ⟨false⟩
/-- `V_1`. -/
abbrev evT : Nat2 ⥤ Blk := (evaluation _ _).obj ⟨true⟩

/-- `(0, X) → M` from `X → M_1`. -/
def inTDesc {X : Blk} {M : Nat2} (f : X ⟶ M.obj ⟨true⟩) : inT.obj X ⟶ M :=
  Discrete.natTrans fun
    | ⟨false⟩ => (0 : (0 : Blk) ⟶ _)
    | ⟨true⟩ => f

/-- `M → (0, X)` from `M_1 → X`. -/
def inTLift {X : Blk} {M : Nat2} (f : M.obj ⟨true⟩ ⟶ X) : M ⟶ inT.obj X :=
  Discrete.natTrans fun
    | ⟨false⟩ => (0 : _ ⟶ (0 : Blk))
    | ⟨true⟩ => f

/-- `(X, 0) → M` from `X → M_{-1}`. -/
def inFDesc {X : Blk} {M : Nat2} (f : X ⟶ M.obj ⟨false⟩) : inF.obj X ⟶ M :=
  Discrete.natTrans fun
    | ⟨false⟩ => f
    | ⟨true⟩ => (0 : (0 : Blk) ⟶ _)

/-- `M → (X, 0)` from `M_{-1} → X`. -/
def inFLift {X : Blk} {M : Nat2} (f : M.obj ⟨false⟩ ⟶ X) : M ⟶ inF.obj X :=
  Discrete.natTrans fun
    | ⟨false⟩ => f
    | ⟨true⟩ => (0 : _ ⟶ (0 : Blk))

/-- `inT ⊣ evT`. -/
def inTAdj : inT ⊣ evT := Adjunction.mkOfUnitCounit
  { unit := 𝟙 _
    counit :=
      { app M := inTDesc (𝟙 _)
        naturality M N f := hom_ext2 (isZero_zero'.eq_of_src _ _) (by simp [inTDesc, inT] <;> rfl) }
    left_triangle := by
      ext X : 2
      exact hom_ext2 (isZero_zero'.eq_of_src _ _) (by simp [inTDesc, inT] <;> rfl)
    right_triangle := by ext M : 2; simp [inTDesc] <;> rfl }

/-- `evT ⊣ inT`. -/
def evTAdj : evT ⊣ inT := Adjunction.mkOfUnitCounit
  { unit :=
      { app M := inTLift (𝟙 _)
        naturality M N f := hom_ext2 (isZero_zero'.eq_of_tgt _ _) (by simp [inTLift, inT] <;> rfl) }
    counit := 𝟙 _
    left_triangle := by ext M : 2; simp [inTLift] <;> rfl
    right_triangle := by
      ext X : 2
      exact hom_ext2 (isZero_zero'.eq_of_tgt _ _) (by simp [inTLift, inT] <;> rfl) }

/-- `inF ⊣ evF`. -/
def inFAdj : inF ⊣ evF := Adjunction.mkOfUnitCounit
  { unit := 𝟙 _
    counit :=
      { app M := inFDesc (𝟙 _)
        naturality M N f := hom_ext2 (by simp [inFDesc, inF] <;> rfl) (isZero_zero'.eq_of_src _ _) }
    left_triangle := by
      ext X : 2
      exact hom_ext2 (by simp [inFDesc, inF] <;> rfl) (isZero_zero'.eq_of_src _ _)
    right_triangle := by ext M : 2; simp [inFDesc] <;> rfl }

/-- `evF ⊣ inF`. -/
def evFAdj : evF ⊣ inF := Adjunction.mkOfUnitCounit
  { unit :=
      { app M := inFLift (𝟙 _)
        naturality M N f := hom_ext2 (by simp [inFLift, inF] <;> rfl) (isZero_zero'.eq_of_tgt _ _) }
    counit := 𝟙 _
    left_triangle := by ext M : 2; simp [inFLift] <;> rfl
    right_triangle := by
      ext X : 2
      exact hom_ext2 (by simp [inFLift, inF] <;> rfl) (isZero_zero'.eq_of_tgt _ _) }

/-- `E : (V_{-1}, V_1) ↦ (0, V_{-1})`. -/
def natE : Nat2 ⥤ Nat2 := evF ⋙ inT

/-- `F : (V_{-1}, V_1) ↦ (V_1, 0)`. -/
def natF : Nat2 ⥤ Nat2 := evT ⋙ inF

/-- `E ⊣ F`. -/
def natAdj : natE ⊣ natF := evFAdj.comp inTAdj

/-- `F ⊣ E`. -/
def natAdj' : natF ⊣ natE := evTAdj.comp inFAdj

instance : natE.IsLeftAdjoint := natAdj.isLeftAdjoint
instance : natE.IsRightAdjoint := natAdj'.isRightAdjoint
instance : natF.IsLeftAdjoint := natAdj'.isLeftAdjoint
instance : natF.IsRightAdjoint := natAdj.isRightAdjoint

instance : natE.Additive where
  map_add := hom_ext2 (isZero_zero'.eq_of_src _ _) rfl
instance : natF.Additive where
  map_add := hom_ext2 rfl (isZero_zero'.eq_of_src _ _)
instance : natE.Linear ℂ where
  map_smul _ _ := hom_ext2 (isZero_zero'.eq_of_src _ _) rfl
instance : natF.Linear ℂ where
  map_smul _ _ := hom_ext2 rfl (isZero_zero'.eq_of_src _ _)

example : PreservesFiniteLimits natE := inferInstance
example : PreservesFiniteColimits natE := inferInstance
example : PreservesFiniteLimits natF := inferInstance
example : PreservesFiniteColimits natF := inferInstance

theorem isZero_inT {X : Blk} (h : IsZero X) : IsZero (inT.obj X) :=
  Functor.isZero _ fun ⟨b⟩ => by cases b; exacts [isZero_zero', h]

theorem isZero_inF {X : Blk} (h : IsZero X) : IsZero (inF.obj X) :=
  Functor.isZero _ fun ⟨b⟩ => by cases b; exacts [h, isZero_zero']

/-- `e² = f² = 0`, `efe = e`, `fef = f` give `[h, e] = 2e`, `[h, f] = -2f`. -/
theorem sl2_rels {K : Type*} [AddCommGroup K] {e f : AddMonoid.End K} (hee : e * e = 0)
    (hff : f * f = 0) (hefe : e * f * e = e) (hfef : f * e * f = f) :
    (e * f - f * e) * e - e * (e * f - f * e) = 2 • e ∧
      (e * f - f * e) * f - f * (e * f - f * e) = -(2 • f) := by
  have h1 : f * e * e = 0 := by rw [mul_assoc, hee, mul_zero]
  have h2 : e * (e * f) = 0 := by rw [← mul_assoc, hee, zero_mul]
  have h3 : e * f * f = 0 := by rw [mul_assoc, hff, mul_zero]
  have h4 : f * (f * e) = 0 := by rw [← mul_assoc, hff, zero_mul]
  constructor
  · rw [sub_mul, mul_sub, h1, h2, ← mul_assoc, hefe, two_nsmul]; abel
  · rw [sub_mul, mul_sub, h3, h4, ← mul_assoc, hfef, two_nsmul]; abel

/-- An `e`, `f`-stable finitely generated subgroup through `v`. -/
theorem locFin {K : Type*} [AddCommGroup K] {e f : AddMonoid.End K} (hee : e * e = 0)
    (hff : f * f = 0) (hefe : e * f * e = e) (hfef : f * e * f = f) (v : K) :
    ∃ W : AddSubgroup K, W.FG ∧ v ∈ W ∧ ∀ w ∈ W, e w ∈ W ∧ f w ∈ W := by
  classical
  have ee : ∀ x, e (e x) = 0 := fun x => congrArg (· x) hee
  have ff : ∀ x, f (f x) = 0 := fun x => congrArg (· x) hff
  have efe : ∀ x, e (f (e x)) = e x := fun x => congrArg (· x) hefe
  have fef : ∀ x, f (e (f x)) = f x := fun x => congrArg (· x) hfef
  let s : Finset K := {v, e v, f v, e (f v), f (e v)}
  refine ⟨AddSubgroup.closure s, ⟨s, rfl⟩, AddSubgroup.subset_closure (by simp [s]), ?_⟩
  have key : ∀ g : AddMonoid.End K, (∀ x ∈ s, g x ∈ AddSubgroup.closure (s : Set K)) →
      ∀ w ∈ AddSubgroup.closure (s : Set K), g w ∈ AddSubgroup.closure (s : Set K) :=
    fun g hg w hw => (AddSubgroup.closure_le
      ((AddSubgroup.closure (s : Set K)).comap (g : K →+ K))).2 (fun x hx => hg x hx) hw
  have mem : ∀ x ∈ s, x ∈ AddSubgroup.closure (s : Set K) := fun x hx =>
    AddSubgroup.subset_closure hx
  intro w hw
  refine ⟨key e (fun x hx => ?_) w hw, key f (fun x hx => ?_) w hw⟩ <;>
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hx <;>
    rcases hx with rfl | rfl | rfl | rfl | rfl <;>
    (try simp only [ee, ff, efe, fef]) <;>
    first | exact AddSubgroup.zero_mem _ | exact mem _ (by simp [s])

/-- `dim V_{-1} + dim V_1`. -/
def dim (M : Nat2) : ℕ := Module.finrank ℂ (M.obj ⟨false⟩) + Module.finrank ℂ (M.obj ⟨true⟩)

theorem blk_injective {X Y : Blk} (f : X ⟶ Y) [Mono f] : Function.Injective f.hom.hom :=
  (ModuleCat.mono_iff_injective ((forget₂ Blk (ModuleCat ℂ)).map f)).1 inferInstance

theorem blk_isIso {X Y : Blk} (f : X ⟶ Y) (h : Function.Bijective f.hom.hom) : IsIso f := by
  have : IsIso ((forget₂ Blk (ModuleCat ℂ)).map f) :=
    (LinearEquiv.ofBijective f.hom.hom h).toModuleIso.isIso_hom
  exact isIso_of_reflects_iso f (forget₂ Blk (ModuleCat ℂ))

theorem blk_finrank_le {X Y : Blk} (f : X ⟶ Y) [Mono f] :
    Module.finrank ℂ X ≤ Module.finrank ℂ Y :=
  LinearMap.finrank_le_finrank_of_injective (blk_injective f)

theorem blk_isIso_of_le {X Y : Blk} (f : X ⟶ Y) [Mono f]
    (h : Module.finrank ℂ Y ≤ Module.finrank ℂ X) : IsIso f :=
  blk_isIso f ⟨blk_injective f, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (le_antisymm (blk_finrank_le f) h)).1 (blk_injective f)⟩

theorem dim_le {A B : Nat2} (f : A ⟶ B) [Mono f] : dim A ≤ dim B := by
  have := (NatTrans.mono_iff_mono_app' (η := f)).1 inferInstance
  exact add_le_add (blk_finrank_le (f.app _)) (blk_finrank_le (f.app _))

theorem isIso_of_dim_le {A B : Nat2} (f : A ⟶ B) [Mono f] (h : dim B ≤ dim A) : IsIso f := by
  have := (NatTrans.mono_iff_mono_app' (η := f)).1 inferInstance
  have h0 := blk_finrank_le (f.app ⟨false⟩)
  have h1 := blk_finrank_le (f.app ⟨true⟩)
  unfold dim at h
  have : ∀ b, IsIso (f.app b) := fun ⟨b⟩ => by
    cases b
    exacts [blk_isIso_of_le _ (by omega), blk_isIso_of_le _ (by omega)]
  exact NatIso.isIso_of_isIso_app f

theorem dim_strictMono (M : Nat2) : StrictMono fun A : Subobject M => dim (A : Nat2) := by
  intro A B hAB
  refine lt_of_le_of_ne (dim_le (Subobject.ofLE A B hAB.le)) fun h => hAB.ne ?_
  have := isIso_of_dim_le (Subobject.ofLE A B hAB.le) h.ge
  exact Subobject.eq_of_comm (asIso (Subobject.ofLE A B hAB.le)) (Subobject.ofLE_arrow _)

theorem isArtinianObject_nat2 (M : Nat2) : IsArtinianObject M :=
  ⟨(dim_strictMono M).wellFoundedLT⟩

theorem isNoetherianObject_nat2 (M : Nat2) : IsNoetherianObject M := by
  let g : Subobject M → Fin (dim M + 1) := fun A =>
    ⟨dim (A : Nat2), Nat.lt_succ_of_le (dim_le (A.arrow))⟩
  have : StrictMono g := fun A B h => dim_strictMono M h
  exact ⟨this.wellFoundedGT⟩

/-- `Hom(M, N) ↪ Hom(M_{-1}, N_{-1}) × Hom(M_1, N_1)`. -/
def homComps (M N : Nat2) :
    (M ⟶ N) →ₗ[ℂ] (M.obj ⟨false⟩ ⟶ N.obj ⟨false⟩) × (M.obj ⟨true⟩ ⟶ N.obj ⟨true⟩) where
  toFun f := (f.app _, f.app _)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance (M N : Nat2) : Module.Finite ℂ (M ⟶ N) :=
  Module.Finite.of_injective (homComps M N) fun _ _ h =>
    hom_ext2 (congrArg Prod.fst h) (congrArg Prod.snd h)

theorem isFiniteLengthLinear_nat2 : IsFiniteLengthLinear ℂ Nat2 := by
  refine ⟨fun M => ⟨isArtinianObject_nat2 M, isNoetherianObject_nat2 M⟩, fun S _ f => ?_⟩
  obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id ℂ f
  refine ⟨c, hc.symm, fun d hd => ?_⟩
  have : (d - c) • 𝟙 S = 0 := by rw [sub_smul, ← hd, hc, sub_self]
  exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_right (id_nonzero S))

theorem simple_cases (S : Nat2) [Simple S] :
    IsZero (S.obj ⟨false⟩) ∨ IsZero (S.obj ⟨true⟩) := by
  let ι : inT.obj (S.obj ⟨true⟩) ⟶ S := inTDesc (𝟙 _)
  have : Mono ι := (NatTrans.mono_iff_mono_app' (η := ι)).2 fun ⟨b⟩ => by
    cases b
    exacts [⟨fun _ _ _ => isZero_zero'.eq_of_tgt _ _⟩, inferInstanceAs (Mono (𝟙 _))]
  by_cases h : ι = 0
  · right
    exact (IsZero.iff_id_eq_zero _).2 (congrArg (fun g => g.app ⟨true⟩) h)
  · left
    have := (Simple.mono_isIso_iff_nonzero ι).2 h
    have : IsIso (ι.app ⟨false⟩) := inferInstance
    exact isZero_zero'.of_iso (asIso (ι.app ⟨false⟩)).symm

/-- `M ≅ (M_{-1}, 0)` when `M_1 = 0`. -/
def isoInF {M : Nat2} (h : IsZero (M.obj ⟨true⟩)) : M ≅ inF.obj (M.obj ⟨false⟩) :=
  Discrete.natIso fun
    | ⟨false⟩ => Iso.refl _
    | ⟨true⟩ => h.isoZero

/-- `M ≅ (0, M_1)` when `M_{-1} = 0`. -/
def isoInT {M : Nat2} (h : IsZero (M.obj ⟨false⟩)) : M ≅ inT.obj (M.obj ⟨true⟩) :=
  Discrete.natIso fun
    | ⟨false⟩ => h.isoZero
    | ⟨true⟩ => Iso.refl _

/-- `X = 1 ∈ End(E)`. -/
abbrev natX : natE ⟶ natE := 𝟙 _
/-- `T = 0 ∈ End(E²)` (`E² = 0`). -/
abbrev natT : natE ⋙ natE ⟶ natE ⋙ natE := 0

theorem isZero_powE (n : ℕ) (M : Nat2) : IsZero ((powE natE (n + 2)).obj M) :=
  isZero_inT isZero_zero'

instance (n : ℕ) : Subsingleton (End (powE natE (n + 2))) :=
  ⟨fun f g => NatTrans.ext (funext fun M => (isZero_powE n M).eq_of_src _ _)⟩

theorem isHeckeAction_nat : IsHeckeAction (.affine (2 : ℂ)) natX natT := by
  refine ⟨by norm_num, by norm_num, fun n => ?_⟩
  match n with
  | 0 => exact ⟨fun a => a.elim0, fun a => a.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | 1 =>
    refine ⟨fun a => ?_, fun a b => by rw [Subsingleton.elim a b], fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
    have : heckeX natX 1 a = 1 := by
      simp only [heckeX, Fin.val_eq_zero a, lt_self_iff_false, dite_false]
      exact Functor.whiskerLeft_id' _
    rw [this]; exact isUnit_one
  | n + 2 => exact ⟨fun _ => isUnit_of_subsingleton _, fun _ _ => Subsingleton.elim _ _,
      fun _ => Subsingleton.elim _ _, fun _ _ _ => Subsingleton.elim _ _,
      fun _ _ _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _,
      fun _ _ _ _ => Subsingleton.elim _ _⟩

/-- The data `(E, F, X, T)` of the minimal categorification of the natural representation
`L(1)` of `sl₂` (Rouquier, Def. 5.20, pdf p. 58). -/
def natData : CategorificationData ℂ Nat2 where
  E := natE
  F := natF
  adj := natAdj
  X := natX
  T := natT
  leftAdjoint := ⟨natAdj'⟩

/-- `q = 2`. -/
def qTwo : ℂˣ := Units.mk0 2 two_ne_zero

/-- The eigen-decomposition of `G` with `Y = 1`: a single eigenvalue `1`. -/
def singleDec (G : Nat2 ⥤ Nat2) [G.Additive] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G] (Y : G ⟶ G) (hY : Y = 𝟙 G) :
    EigenDecomposition G Y ({1} : Set ℂ) where
  part _ := G
  incl _ := 𝟙 _
  proj _ := 𝟙 _
  incl_proj _ := Category.comp_id _
  incl_proj_of_ne i j h := absurd (Subsingleton.elim i j) h
  sum_eq _ := ⟨Finset.univ, by simp⟩
  diag i j h := absurd (Subsingleton.elim i j) h
  eigen i M := by
    subst hY
    obtain ⟨i, hi⟩ := i
    rw [Set.mem_singleton_iff] at hi
    subst hi
    simp only [Category.comp_id, NatTrans.id_app, map_one]
    exact ⟨1, by rw [pow_one]; exact sub_self _⟩

/-- `E = E_1`. -/
def natEDec : EigenDecomposition natE natX ({1} : Set ℂ) := singleDec natE natX rfl

/-- `F = F_1`. -/
def natFDec : EigenDecomposition natF (conjugateEquiv natAdj natAdj natX) ({1} : Set ℂ) :=
  singleDec natF _ (conjugateEquiv_id natAdj)

theorem shiftCartan_two (i j : ({1} : Set ℂ)) : shiftCartan qTwo {1} i j = 2 := by
  simp [shiftCartan, Subsingleton.elim i j]

theorem hecke_qTwo :
    IsHeckeAction (if (qTwo : ℂ) = 1 then .degenerate else .affine (qTwo : ℂ)) natX natT := by
  have : (qTwo : ℂ) = 2 := rfl
  rw [this, if_neg (by norm_num)]
  exact isHeckeAction_nat

theorem isPerfPair_mul : (LinearMap.mul ℤ ℤ).IsPerfPair where
  bijective_left := ⟨fun a b h => by simpa using LinearMap.congr_fun h 1,
    fun f => ⟨f 1, LinearMap.ext_ring (by simp)⟩⟩
  bijective_right := ⟨fun a b h => by simpa using LinearMap.congr_fun h 1,
    fun f => ⟨f 1, LinearMap.ext_ring (by simp)⟩⟩

/-- The weights of `SL₂` (`L = ℤ`, `α = 2`, `α^∨ = id`) on the Cartan matrix of `I_q`. -/
def rootDatumTwo : WeightData (shiftCartan qTwo {1}) ℤ where
  simpleRoot _ := 2
  simpleCoroot _ := AddMonoidHom.id ℤ
  pairing_simpleCoroot_simpleRoot i j := by rw [shiftCartan_two]; rfl

/-- `V_λ`: `V_{-1} = (·, 0)`, `V_1 = (0, ·)`, `V_λ = 0` otherwise. -/
def natWeight (l : ℤ) : ObjectProperty Nat2 := fun M =>
  IsZero M ∨ (l = -1 ∧ IsZero (M.obj ⟨true⟩)) ∨ (l = 1 ∧ IsZero (M.obj ⟨false⟩))

/-- The two weight summands of `M`. -/
def wSum (M : Nat2) (l : ℤ) : Nat2 :=
  if l = -1 then inF.obj (M.obj ⟨false⟩) else inT.obj (M.obj ⟨true⟩)

theorem wSum_neg (M : Nat2) : wSum M (-1) = inF.obj (M.obj ⟨false⟩) := if_pos rfl

theorem wSum_pos (M : Nat2) : wSum M 1 = inT.obj (M.obj ⟨true⟩) := if_neg (by decide)

/-- The inclusions of the weight summands. -/
def wInc (M : Nat2) (l : ℤ) : wSum M l ⟶ M :=
  if h : l = -1 then eqToHom (by rw [wSum, if_pos h]) ≫ inFDesc (𝟙 _)
  else eqToHom (by rw [wSum, if_neg h]) ≫ inTDesc (𝟙 _)

/-- `M` is the coproduct of its two weight summands. -/
def wColim (M : Nat2) :
    IsColimit (Cofan.mk M fun l : ({-1, 1} : Finset ℤ) => wInc M l) :=
  mkCofanColimit _
    (fun t => Discrete.natTrans fun
      | ⟨false⟩ => eqToHom (by rw [wSum_neg]; rfl) ≫ (t.inj ⟨-1, by simp⟩).app ⟨false⟩
      | ⟨true⟩ => eqToHom (by rw [wSum_pos]; rfl) ≫ (t.inj ⟨1, by simp⟩).app ⟨true⟩)
    (fun t ⟨l, hl⟩ => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with rfl | rfl
      · exact hom_ext2 (by simp [wInc, inFDesc]; rfl) (isZero_zero'.eq_of_src _ _)
      · exact hom_ext2 (isZero_zero'.eq_of_src _ _) (by simp [wInc, inTDesc]; rfl))
    (fun t m hm => hom_ext2
      (by rw [← hm ⟨-1, by simp⟩]; simp [wInc, inFDesc]; rfl)
      (by rw [← hm ⟨1, by simp⟩]; simp [wInc, inTDesc]; rfl))

theorem isWeightDecomposition_nat : IsWeightDecomposition Nat2 natWeight := by
  refine ⟨fun l μ hlμ M N hM hN f => ?_, fun M => ⟨{-1, 1}, fun l => wSum M l, fun ⟨l, hl⟩ => ?_,
    ⟨(wColim M).coconePointUniqueUpToIso (colimit.isColimit _)⟩⟩⟩
  · rcases hM with hM | ⟨rfl, hM⟩ | ⟨rfl, hM⟩
    · exact hM.eq_of_src _ _
    all_goals rcases hN with hN | ⟨rfl, hN⟩ | ⟨rfl, hN⟩
    all_goals first
      | exact hN.eq_of_tgt _ _
      | exact absurd rfl hlμ
      | exact hom_ext2 (hN.eq_of_tgt _ _) (hM.eq_of_src _ _)
      | exact hom_ext2 (hM.eq_of_src _ _) (hN.eq_of_tgt _ _)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · show natWeight (-1) (wSum M (-1)); rw [wSum_neg]; exact Or.inr (Or.inl ⟨rfl, isZero_zero'⟩)
    · show natWeight 1 (wSum M 1); rw [wSum_pos]; exact Or.inr (Or.inr ⟨rfl, isZero_zero'⟩)

/-- `G = 𝟭 ⊕ 𝟭` on finite-dimensional spaces. -/
abbrev dblG : Blk ⥤ Blk := 𝟭 Blk ⊞ 𝟭 Blk

/-- `Y = 1 ⊕ 2 ∈ End(G)`. -/
def dblY : dblG ⟶ dblG := biprod.fst ≫ biprod.inl + (2 : ℂ) • (biprod.snd ≫ biprod.inr)

/-- `G → G_i`. -/
def dblProj (i : ({1, 2} : Set ℂ)) : dblG ⟶ 𝟭 Blk :=
  if (i : ℂ) = 1 then biprod.fst else biprod.snd

/-- `G_i → G`. -/
def dblIncl (i : ({1, 2} : Set ℂ)) : 𝟭 Blk ⟶ dblG :=
  if (i : ℂ) = 1 then biprod.inl else biprod.inr

theorem mem_one_two (i : ({1, 2} : Set ℂ)) : (i : ℂ) = 1 ∨ (i : ℂ) = 2 := by
  have := i.2
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
  exact this

theorem two_ne_one' : (2 : ℂ) ≠ 1 := by norm_num

/-- `𝟭 ⊕ 𝟭 = G_1 ⊕ G_2`, the generalized eigenspaces of `Y = 1 ⊕ 2` on finite-dimensional
spaces (Rouquier, Def. 5.29, pdf p. 65). -/
def eigenDecompositionDbl : EigenDecomposition dblG dblY ({1, 2} : Set ℂ) where
  part _ := 𝟭 Blk
  incl := dblIncl
  proj := dblProj
  incl_proj i := by
    rcases mem_one_two i with h | h <;> simp [dblIncl, dblProj, h, two_ne_one']
  incl_proj_of_ne i j hij := by
    rcases mem_one_two i with h | h <;> rcases mem_one_two j with h' | h'
    all_goals first
      | exact absurd (Subtype.ext (h.trans h'.symm)) hij
      | simp [dblIncl, dblProj, h, h', two_ne_one']
  sum_eq M := by
    refine ⟨{⟨1, by simp⟩, ⟨2, by simp⟩}, ?_⟩
    rw [Finset.sum_pair (fun h => two_ne_one' (congrArg Subtype.val h).symm)]
    simp only [dblIncl, dblProj, ite_true, if_neg two_ne_one', ← NatTrans.app_add,
      biprod.total, NatTrans.id_app]
  diag i j hij := by
    rcases mem_one_two i with h | h <;> rcases mem_one_two j with h' | h'
    all_goals first
      | exact absurd (Subtype.ext (h.trans h'.symm)) hij
      | simp [dblIncl, dblProj, dblY, h, h', two_ne_one']
  eigen i M := by
    refine ⟨1, ?_⟩
    rw [pow_one, sub_eq_zero]
    rcases mem_one_two i with h | h
    · simp [dblIncl, dblProj, dblY, h, two_ne_one']
    · simp [dblIncl, dblProj, dblY, h, two_ne_one', Algebra.algebraMap_eq_smul_one]

/-- The divided powers `E^{(n)}` of `E` in the minimal categorification of `L(1)`: the
symmetrizer of the Hecke action on `E^n` is `1` for `n ≤ 1` and `E^n = 0` for `n ≥ 2`, so
`E^{(n)} = E^n` (Rouquier, §5.3.2, pdf p. 57). -/
def natDividedPowers : DividedPowers (powE natE) (fun _ => 1) :=
  Sanity.trivialDividedPowers _

end QT.Witnesses.RepresentationTheory.Categorification.TwoKacMoody.SLTwo
