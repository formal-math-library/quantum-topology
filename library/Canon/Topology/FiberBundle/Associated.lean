import Canon.Topology.FiberBundle.Principal
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Maps.OpenQuotient


open Bundle MulOpposite Topology Set

universe u

section LeftTranslation

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

def Homeomorph.mulLeftHom : G →* (G ≃ₜ G) where
  toFun := Homeomorph.mulLeft
  map_one' := Homeomorph.ext fun x ↦ one_mul x
  map_mul' a b := Homeomorph.ext fun x ↦ mul_assoc a b x

end LeftTranslation

namespace PrincipalBundle

variable {G : Type*} [Group G] [TopologicalSpace G] {B : Type*} [TopologicalSpace B]

section Associated

def AssociatedRel (P : PrincipalBundle.{u} G B) (F : Type*) [MulAction G F] (x y : P.E × F) :
    Prop :=
  ∃ g : G, y = (op g • x.1, g⁻¹ • x.2)

def Associated (P : PrincipalBundle.{u} G B) (F : Type*) [MulAction G F] : Type _ :=
  Quot (P.AssociatedRel F)

variable {P : PrincipalBundle.{u} G B} {F : Type*} [MulAction G F]

instance [TopologicalSpace F] : TopologicalSpace (P.Associated F) :=
  inferInstanceAs (TopologicalSpace (Quot _))

def Associated.mk (P : PrincipalBundle.{u} G B) (x : P.E × F) : P.Associated F := Quot.mk _ x

def Associated.proj : P.Associated F → B :=
  Quot.lift (fun x ↦ P.proj x.1) (by rintro _ _ ⟨g, rfl⟩; exact (P.proj_smul _ _).symm)

variable [TopologicalSpace F] [ContinuousSMul G F]

noncomputable def Associated.trivialization (e : Trivialization G P.proj)
    (he : ∀ p ∈ e.source, ∀ g : G, (e (op g • p)).2 = (e p).2 * g) :
    Trivialization F (Associated.proj : P.Associated F → B) := by
  classical
  have hP : Continuous P.proj := continuous_iff_continuousAt.2 fun p ↦ by
    obtain ⟨e, hb, -⟩ := P.exists_trivialization (P.proj p)
    exact e.continuousAt_proj (e.mem_source.2 hb)
  have hq : Continuous (Associated.proj : P.Associated F → B) :=
    continuous_quot_lift _ (hP.comp continuous_fst)
  have hmk : ∀ (p : P.E) (f : F) (g : G),
      Associated.mk P (op g • p, g⁻¹ • f) = Associated.mk P (p, f) :=
    fun _ _ g ↦ (Quot.sound ⟨g, rfl⟩).symm
  have hsymm : ∀ b ∈ e.baseSet, ∀ g : G,
      e.toOpenPartialHomeomorph.symm (b, g) = op g • e.toOpenPartialHomeomorph.symm (b, 1) := by
    intro b hb g
    set p₀ := e.toOpenPartialHomeomorph.symm (b, 1)
    have h₀ : P.proj p₀ = b := e.proj_symm_apply' hb
    have hs₀ : p₀ ∈ e.source := e.mem_source.2 (h₀ ▸ hb)
    have hs : op g • p₀ ∈ e.source := e.mem_source.2 (by rw [P.proj_smul, h₀]; exact hb)
    have h₁ : e p₀ = (b, 1) := e.apply_symm_apply' hb
    have : e (e.toOpenPartialHomeomorph.symm (b, g)) = e (op g • p₀) := by
      rw [e.apply_symm_apply' hb, ← e.mk_proj_snd hs, he p₀ hs₀, P.proj_smul, h₀, h₁, one_mul]
    exact e.injOn (e.map_target (e.mem_target.2 hb)) hs this
  let φ : P.Associated F → B × F := Quot.lift (fun x ↦ if P.proj x.1 ∈ e.baseSet then
      (P.proj x.1, (e x.1).2 • x.2) else (P.proj x.1, Classical.choice ⟨x.2⟩)) (by
    rintro ⟨p, f⟩ _ ⟨g, rfl⟩
    simp only [P.proj_smul]
    split_ifs with h
    · rw [he p (e.mem_source.2 h), mul_smul, smul_inv_smul]
    · rfl)
  have hφ : ∀ p f, P.proj p ∈ e.baseSet → φ (Quot.mk _ (p, f)) = (P.proj p, (e p).2 • f) :=
    fun _ _ h ↦ if_pos h
  have hφ₁ : ∀ z, (φ z).1 = Associated.proj z := by
    rintro ⟨⟨p, f⟩⟩
    show (if P.proj p ∈ e.baseSet then ((P.proj p, (e p).2 • f) : B × F)
      else (P.proj p, Classical.choice ⟨f⟩)).1 = P.proj p
    split_ifs <;> rfl
  exact
  { toFun := φ
    invFun := fun x ↦ Associated.mk P (e.toOpenPartialHomeomorph.symm (x.1, 1), x.2)
    source := Associated.proj ⁻¹' e.baseSet
    target := e.baseSet ×ˢ univ
    map_source' := by
      rintro ⟨⟨p, f⟩⟩ (h : P.proj p ∈ e.baseSet)
      rw [hφ p f h]
      exact ⟨h, trivial⟩
    map_target' := by
      rintro ⟨b, f⟩ ⟨hb, -⟩
      change P.proj (e.toOpenPartialHomeomorph.symm (b, 1)) ∈ e.baseSet
      rw [e.proj_symm_apply' hb]
      exact hb
    left_inv' := by
      rintro ⟨⟨p, f⟩⟩ (h : P.proj p ∈ e.baseSet)
      change Associated.mk P (e.toOpenPartialHomeomorph.symm ((φ (Quot.mk _ (p, f))).1, 1),
        (φ (Quot.mk _ (p, f))).2) = Associated.mk P (p, f)
      rw [hφ p f h]
      have hp : p ∈ e.source := e.mem_source.2 h
      have hp₀ : op (e p).2 • e.toOpenPartialHomeomorph.symm (P.proj p, 1) = p := by
        rw [← hsymm _ h, e.mk_proj_snd hp]
        exact e.left_inv hp
      rw [← hmk _ _ (e p).2, inv_smul_smul, hp₀]
    right_inv' := by
      rintro ⟨b, f⟩ ⟨hb, -⟩
      replace hb : b ∈ e.baseSet := hb
      have h₁ : P.proj (e.toOpenPartialHomeomorph.symm (b, 1)) = b := e.proj_symm_apply' hb
      have hb' : P.proj (e.toOpenPartialHomeomorph.symm (b, 1)) ∈ e.baseSet := h₁.symm ▸ hb
      change φ (Quot.mk _ (e.toOpenPartialHomeomorph.symm (b, 1), f)) = (b, f)
      rw [hφ _ f hb', h₁, e.apply_symm_apply' hb, one_smul]
    open_source := e.open_baseSet.preimage hq
    open_target := e.open_baseSet.prod isOpen_univ
    continuousOn_toFun := by
      refine (isQuotientMap_quot_mk.continuousOn_isOpen_iff (e.open_baseSet.preimage hq)).2 ?_
      refine ContinuousOn.congr (f := fun x : P.E × F ↦ (P.proj x.1, (e x.1).2 • x.2)) ?_ ?_
      · exact (hP.comp continuous_fst).continuousOn.prodMk
          (((continuous_snd.comp_continuousOn e.toOpenPartialHomeomorph.continuousOn).comp
            continuous_fst.continuousOn fun x hx ↦ e.mem_source.2 hx).smul
            continuous_snd.continuousOn)
      · rintro ⟨p, f⟩ (h : P.proj p ∈ e.baseSet)
        exact hφ p f h
    continuousOn_invFun := by
      refine continuous_quot_mk.comp_continuousOn ?_
      exact (e.toOpenPartialHomeomorph.continuousOn_symm.comp
        (continuous_fst.prodMk continuous_const).continuousOn
        fun x hx ↦ e.mem_target.2 hx.1).prodMk continuous_snd.continuousOn
    baseSet := e.baseSet
    open_baseSet := e.open_baseSet
    source_eq := rfl
    target_eq := rfl
    proj_toFun := fun z _ ↦ hφ₁ z }

end Associated

section ExtendGroup

variable {K : Type*} [Group K] [TopologicalSpace K]

def MixingRel (ρ : G →ₜ* K) (P : PrincipalBundle.{u} G B) (x y : P.E × K) : Prop :=
  ∃ h : G, y = (op h⁻¹ • x.1, ρ h * x.2)

/-- The space of classes `[p, k]` of pairs in `P.E × K` under `MixingRel`: extension of the
structure group of `P` along `ρ`.

Convention: the set of points of ρn(P): the classes of pairs (p, g) under the mixing rule, for any continuous homomorphism; the principal On-bundle ρn(P) → X is `extendGroupBundle`, whose total space this is, with projection `extendGroup.proj`, action `extendGroup.smul`, charts `extendGroup.trivialization`.
-/
def extendGroup (ρ : G →ₜ* K) (P : PrincipalBundle.{u} G B) : Type _ := Quot (MixingRel ρ P)

variable {ρ : G →ₜ* K} {P : PrincipalBundle.{u} G B}

instance : TopologicalSpace (P.extendGroup ρ) := inferInstanceAs (TopologicalSpace (Quot _))

def extendGroup.mk (ρ : G →ₜ* K) (x : P.E × K) : P.extendGroup ρ := Quot.mk _ x

def extendGroup.proj : P.extendGroup ρ → B :=
  Quot.lift (fun x ↦ P.proj x.1) (by rintro _ _ ⟨h, rfl⟩; exact (P.proj_smul _ _).symm)

def extendGroup.smul (z : P.extendGroup ρ) (a : K) : P.extendGroup ρ :=
  Quot.map (fun x ↦ (x.1, x.2 * a))
    (by rintro _ _ ⟨h, rfl⟩; exact ⟨h, by simp only [op_inv, mul_assoc]⟩) z

def extendGroup.homeomorphAssociated (ρ : G →ₜ* K) (P : PrincipalBundle.{u} G B) :
    letI := MulAction.compHom K ρ.toMonoidHom
    P.extendGroup ρ ≃ₜ P.Associated K :=
  letI := MulAction.compHom K ρ.toMonoidHom
  have h₁ : ∀ x y, MixingRel ρ P x y → P.AssociatedRel K x y := by
    rintro x _ ⟨h, rfl⟩
    exact ⟨h⁻¹, by
      simp only [op_inv, inv_inv, MulAction.compHom_smul_def, ContinuousMonoidHom.coe_toMonoidHom,
        MonoidHom.coe_coe, smul_eq_mul]⟩
  have h₂ : ∀ x y, P.AssociatedRel K x y → MixingRel ρ P x y := by
    rintro x _ ⟨g, rfl⟩
    exact ⟨g⁻¹, by
      simp only [MulAction.compHom_smul_def, ContinuousMonoidHom.coe_toMonoidHom,
        MonoidHom.coe_coe, map_inv, smul_eq_mul, inv_inv]⟩
  { toFun := Quot.map id h₁
    invFun := Quot.map id h₂
    left_inv := by rintro ⟨x⟩; rfl
    right_inv := by rintro ⟨x⟩; rfl
    continuous_toFun := continuous_quot_lift _ continuous_quot_mk
    continuous_invFun := continuous_quot_lift _ continuous_quot_mk }

instance : MulAction Kᵐᵒᵖ (P.extendGroup ρ) where
  smul a z := z.smul a.unop
  one_smul z := by
    induction z using Quot.ind with
    | mk x => exact congrArg (extendGroup.mk ρ) (Prod.ext rfl (mul_one x.2))
  mul_smul a b z := by
    induction z using Quot.ind with
    | mk x => exact congrArg (extendGroup.mk ρ) (Prod.ext rfl (mul_assoc _ _ _).symm)

instance [ContinuousMul K] : ContinuousSMul Kᵐᵒᵖ (P.extendGroup ρ) := by
  have hopen : IsOpenMap (extendGroup.mk (P := P) ρ) := by
    intro U hU
    let Q : P.E × K → Prop := fun y ↦ ∃ h : G, (op h • y.1, ρ h⁻¹ * y.2) ∈ U
    have hQ : ∀ x y, MixingRel ρ P x y → Q x = Q y := by
      rintro x _ ⟨h₀, rfl⟩
      refine propext ⟨fun ⟨h, hh⟩ ↦ ⟨h₀ * h, ?_⟩, fun ⟨h, hh⟩ ↦ ⟨h₀⁻¹ * h, ?_⟩⟩
      · show (op (h₀ * h) • op h₀⁻¹ • x.1, ρ (h₀ * h)⁻¹ * (ρ h₀ * x.2)) ∈ U
        rwa [smul_smul, ← op_mul, inv_mul_cancel_left, ← mul_assoc, ← map_mul, mul_inv_rev,
          inv_mul_cancel_right]
      · change (op h • op h₀⁻¹ • x.1, ρ h⁻¹ * (ρ h₀ * x.2)) ∈ U at hh
        show (op (h₀⁻¹ * h) • x.1, ρ (h₀⁻¹ * h)⁻¹ * x.2) ∈ U
        rw [mul_inv_rev, inv_inv]
        rwa [smul_smul, ← op_mul, ← mul_assoc, ← map_mul] at hh
    have hpre : extendGroup.mk ρ ⁻¹' (extendGroup.mk ρ '' U) = {y | Q y} := by
      ext y
      refine ⟨?_, fun ⟨h, hh⟩ ↦ ⟨_, hh, (Quot.sound ⟨h⁻¹, by
        simp only [map_inv, inv_inv]⟩).symm⟩⟩
      rintro ⟨x, hx, hxy⟩
      have hx' : Quot.lift Q hQ (extendGroup.mk ρ x) := show Q x from ⟨1, by
        simpa only [op_one, one_smul, inv_one, map_one, one_mul, Prod.mk.eta] using hx⟩
      rw [hxy] at hx'
      exact hx'
    refine isQuotientMap_quot_mk.isOpen_preimage.1 ?_
    change IsOpen (extendGroup.mk ρ ⁻¹' (extendGroup.mk ρ '' U))
    rw [hpre, ofPred_exists]
    exact isOpen_iUnion fun h ↦ hU.preimage <|
      (continuous_const_smul _).comp continuous_fst |>.prodMk <|
        continuous_const.mul continuous_snd
  have hq : IsQuotientMap (Prod.map id (extendGroup.mk (P := P) ρ) :
      Kᵐᵒᵖ × (P.E × K) → Kᵐᵒᵖ × P.extendGroup ρ) :=
    (IsOpenQuotientMap.id.prodMap
      ⟨Quot.mk_surjective, continuous_quot_mk, hopen⟩).isQuotientMap
  refine ⟨hq.continuous_iff.2 ?_⟩
  exact continuous_quot_mk.comp ((continuous_fst.comp continuous_snd).prodMk
    ((continuous_snd.comp continuous_snd).mul (continuous_unop.comp continuous_fst)))

variable [IsTopologicalGroup K]

noncomputable def extendGroup.trivialization (e : Trivialization G P.proj)
    (he : ∀ p ∈ e.source, ∀ g : G, (e (op g • p)).2 = (e p).2 * g) :
    Trivialization K (extendGroup.proj : P.extendGroup ρ → B) :=
  letI := MulAction.compHom K ρ.toMonoidHom
  haveI : ContinuousSMul G K := ⟨(ρ.continuous.comp continuous_fst).mul continuous_snd⟩
  let T := (Associated.trivialization (F := K) e he).compHomeomorph
    (extendGroup.homeomorphAssociated ρ P)
  have hproj : Associated.proj ∘ extendGroup.homeomorphAssociated ρ P = extendGroup.proj :=
    funext fun z ↦ Quot.inductionOn z fun _ ↦ rfl
  { toOpenPartialHomeomorph := T.toOpenPartialHomeomorph
    baseSet := T.baseSet
    open_baseSet := T.open_baseSet
    source_eq := hproj ▸ T.source_eq
    target_eq := T.target_eq
    proj_toFun := fun z hz ↦ (T.proj_toFun z hz).trans (congrFun hproj z) }

noncomputable def extendGroupBundle (ρ : G →ₜ* K) (P : PrincipalBundle.{u} G B) :
    PrincipalBundle K B where
  E := P.extendGroup ρ
  proj := extendGroup.proj
  proj_smul _ z := Quot.inductionOn z fun _ ↦ rfl
  exists_trivialization b := by
    obtain ⟨e, hb, he⟩ := P.exists_trivialization b
    refine ⟨extendGroup.trivialization e he, hb, ?_⟩
    rintro ⟨⟨p, k⟩⟩ (hp : P.proj p ∈ e.baseSet) a
    let _ : MulAction G K := MulAction.compHom K ρ.toMonoidHom
    have : ContinuousSMul G K := ⟨(ρ.continuous.comp continuous_fst).mul continuous_snd⟩
    have hmk : ∀ k' : K, Associated.trivialization e he (Associated.mk P (p, k')) =
        (P.proj p, (e p).2 • k') := fun _ ↦ by
      classical
      exact if_pos hp
    change (Associated.trivialization (F := K) e he (Associated.mk P (p, k * a))).2 =
      (Associated.trivialization (F := K) e he (Associated.mk P (p, k))).2 * a
    rw [hmk, hmk]
    exact (mul_assoc _ _ _).symm

end ExtendGroup

end PrincipalBundle
