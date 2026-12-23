import Canon.AlgebraicGeometry.Stack.BunG.Higgs.Gerbe
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.CategoryTheory.SingleObj

noncomputable section

open CategoryTheory Limits

namespace RT.Witnesses.AlgebraicGeometry.Stack.BunG.Higgs.Gerbe

/-- The group `ℤ/2 = {1, σ}`, written multiplicatively. -/
abbrev CTwo := Multiplicative (ZMod 2)

/-- An arrow of the one-object category `Bℤ/2` as an element of `ℤ/2`. -/
abbrev toCTwo {X Y : SingleObj CTwo} (g : X ⟶ Y) : CTwo := g

/-- `ℤ/2` has two elements. -/
lemma cTwo_cases (g : CTwo) : g = 1 ∨ g = Multiplicative.ofAdd 1 := by
  revert g; decide

/-- `σ` acts on `A` by `s`, and `1` by the identity. -/
def involAct {A : Type} [AddCommGroup A] (s : A →+ A) (g : CTwo) : A →+ A :=
  if g = 1 then AddMonoidHom.id A else s

/-- For an involution `s`, `involAct s` is an action. -/
lemma involAct_mul {A : Type} [AddCommGroup A] (s : A →+ A) (hs : ∀ a, s (s a) = a)
    (g h : CTwo) (x : A) : involAct s (g * h) x = involAct s g (involAct s h x) := by
  rcases cTwo_cases g with rfl | rfl <;> rcases cTwo_cases h with rfl | rfl <;>
    simp [involAct, hs, ← ofAdd_add, show (1 + 1 : ZMod 2) = 0 from rfl]

/-- An equivariant map commutes with the actions. -/
lemma involAct_comm {A B : Type} [AddCommGroup A] [AddCommGroup B] {s : A →+ A} {t : B →+ B}
    (φ : A →+ B) (hφ : ∀ a, φ (s a) = t (φ a)) (g : CTwo) (x : A) :
    φ (involAct s g x) = involAct t g (φ x) := by
  rcases cTwo_cases g with rfl | rfl <;> simp [involAct, hφ]

/-- The `ℤ/2`-module `A` on which `σ` acts by the involution `s`, as a presheaf of abelian
groups on the one-object category `Bℤ/2`. -/
def involPresheaf (A : Type) [AddCommGroup A] (s : A →+ A) (hs : ∀ a, s (s a) = a) :
    (SingleObj CTwo)ᵒᵖ ⥤ AddCommGrpCat.{0} where
  obj _ := .of A
  map g := AddCommGrpCat.ofHom (involAct s (toCTwo g.unop))
  map_id _ := by ext; simp [involAct]; rfl
  map_comp f g := by
    ext (x : A)
    change involAct s ((toCTwo f.unop) * (toCTwo g.unop)) x =
      involAct s (toCTwo g.unop) (involAct s (toCTwo f.unop) x)
    rw [mul_comm]
    exact involAct_mul s hs _ _ x

/-- An equivariant map of involution modules, as a morphism of presheaves on `Bℤ/2`. -/
def involHom {A B : Type} [AddCommGroup A] [AddCommGroup B] {s : A →+ A} {t : B →+ B}
    {hs : ∀ a, s (s a) = a} {ht : ∀ b, t (t b) = b} (φ : A →+ B) (hφ : ∀ a, φ (s a) = t (φ a)) :
    involPresheaf A s hs ⟶ involPresheaf B t ht where
  app _ := AddCommGrpCat.ofHom φ
  naturality _ _ g := by
    ext (x : A)
    exact involAct_comm φ hφ (toCTwo g.unop) x

/-- The swap `(a, b) ↦ (b, a)`, the action of `σ` on `F₂[ℤ/2] = F₂ × F₂`. -/
abbrev swapF2 : ZMod 2 × ZMod 2 →+ ZMod 2 × ZMod 2 :=
  (AddMonoidHom.snd _ _).prod (AddMonoidHom.fst _ _)

/-- The trivial module `F₂`. -/
abbrev trivF2 := involPresheaf (ZMod 2) (AddMonoidHom.id _) fun _ => rfl

/-- The regular module `F₂[ℤ/2] = F₂ × F₂` (`a + bσ ↦ (a, b)`), `σ` swapping the
factors. -/
abbrev regF2 := involPresheaf (ZMod 2 × ZMod 2) swapF2 fun _ => rfl

/-- `F₂[ℤ/2] ⊕ F₂[ℤ/2]`, `σ` swapping the factors of each summand. -/
abbrev regF2Sq := involPresheaf ((ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2))
  (swapF2.prodMap swapF2) fun _ => rfl

/-- `F₂ → F₂[ℤ/2]`, `1 ↦ 1 + σ`. -/
def normIncl : ZMod 2 →+ ZMod 2 × ZMod 2 := (AddMonoidHom.id _).prod (AddMonoidHom.id _)

/-- Multiplication by `1 + σ` on `F₂[ℤ/2]`. -/
def normMul : ZMod 2 × ZMod 2 →+ ZMod 2 × ZMod 2 :=
  normIncl.comp (AddMonoidHom.fst _ _ + AddMonoidHom.snd _ _)

/-- The augmentation `F₂[ℤ/2] → F₂`. -/
def augF2 : ZMod 2 × ZMod 2 →+ ZMod 2 := AddMonoidHom.fst _ _ + AddMonoidHom.snd _ _

/-- `x ↦ (x, 0)`, the inclusion of `T` in `L₀ = T ⊕ K₀`. -/
def inlF2 : ZMod 2 × ZMod 2 →+ (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2) :=
  AddMonoidHom.inl _ _

/-- `(t, k) ↦ k`, the projection `L₀ = T ⊕ K₀ → K₀`. -/
def sndF2 : (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2) →+ ZMod 2 × ZMod 2 :=
  AddMonoidHom.snd _ _

/-- `x ↦ (x, (1 + σ) x)`, the differential `d_L : K₋₁ → T ⊕ K₀`. -/
def liftF2 : ZMod 2 × ZMod 2 →+ (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2) :=
  (AddMonoidHom.id _).prod normMul

/-- Sheaves for `⊥` on `Bℤ/2` (the canonical topology there) are presheaves. -/
abbrev toSheafBZTwo :
    ((SingleObj CTwo)ᵒᵖ ⥤ AddCommGrpCat.{0}) ⥤
      Sheaf (⊥ : GrothendieckTopology (SingleObj CTwo)) AddCommGrpCat.{0} :=
  (sheafBotEquivalence AddCommGrpCat.{0}).inverse

/-- The band `F₂ → F₂[ℤ/2]`, `1 ↦ 1 + σ` (also `ι : Z ↪ T`). -/
def bandNat : trivF2 ⟶ regF2 := involHom normIncl fun _ => rfl

/-- The differential `1 + σ` of `F₂[ℤ/2]`. -/
def dNat : regF2 ⟶ regF2 := involHom normMul fun x => by
  simp [normMul, normIncl, add_comm]

/-- The augmentation `F₂[ℤ/2] → F₂`. -/
def augNat : regF2 ⟶ trivF2 := involHom augF2 fun x => by simp [augF2, add_comm]

/-- `T → T ⊕ K₀`. -/
def inlNat : regF2 ⟶ regF2Sq := involHom inlF2 fun x => by simp [inlF2]; rfl

/-- `T ⊕ K₀ → K₀`. -/
def sndNat : regF2Sq ⟶ regF2 := involHom sndF2 fun x => by simp [sndF2]

/-- `d_L = (id, 1 + σ) : K₋₁ → T ⊕ K₀`. -/
def liftNat : regF2 ⟶ regF2Sq := involHom liftF2 fun x => by
  simp [liftF2, normMul, normIncl, add_comm]

lemma bandNat_dNat : bandNat ≫ dNat = 0 := by
  ext k (x : ZMod 2)
  change normMul (normIncl x) = 0
  revert x; decide

lemma dNat_augNat : dNat ≫ augNat = 0 := by
  ext k (x : ZMod 2 × ZMod 2)
  change augF2 (normMul x) = 0
  revert x; decide

lemma inlNat_sndNat : inlNat ≫ sndNat = 0 := by
  ext k (x : ZMod 2 × ZMod 2)
  change sndF2 (inlF2 x) = 0
  revert x; decide

lemma liftNat_sndNat : liftNat ≫ sndNat = dNat := by
  ext k (x : ZMod 2 × ZMod 2)
  change sndF2 (liftF2 x) = normMul x
  revert x; decide

lemma bandNat_liftNat : bandNat ≫ liftNat = bandNat ≫ inlNat := by
  ext k (x : ZMod 2)
  change liftF2 (normIncl x) = inlF2 (normIncl x)
  revert x; decide

/-- `F₂ --(1+σ)--> F₂[ℤ/2] --(1+σ)--> F₂[ℤ/2]` on the underlying groups. -/
def normComplexAb : ShortComplex AddCommGrpCat.{0} :=
  ShortComplex.mk (AddCommGrpCat.ofHom normIncl) (AddCommGrpCat.ofHom normMul)
    (AddCommGrpCat.ext fun x => by revert x; decide)

/-- `F₂[ℤ/2] --(1+σ)--> F₂[ℤ/2] --aug--> F₂` on the underlying groups. -/
def augComplexAb : ShortComplex AddCommGrpCat.{0} :=
  ShortComplex.mk (AddCommGrpCat.ofHom normMul) (AddCommGrpCat.ofHom augF2)
    (AddCommGrpCat.ext fun x => by revert x; decide)

/-- `T --inl--> T ⊕ K₀ --snd--> K₀` on the underlying groups. -/
def torComplexAb : ShortComplex AddCommGrpCat.{0} :=
  ShortComplex.mk (AddCommGrpCat.ofHom inlF2) (AddCommGrpCat.ofHom sndF2)
    (AddCommGrpCat.ext fun x => by revert x; decide)

instance : Mono normComplexAb.f := (AddCommGrpCat.mono_iff_injective _).2
  (show Function.Injective normIncl by decide)

instance : Epi augComplexAb.g := (AddCommGrpCat.epi_iff_surjective _).2
  (show Function.Surjective augF2 by decide)

instance : Mono torComplexAb.f := (AddCommGrpCat.mono_iff_injective _).2
  (show Function.Injective inlF2 by decide)

lemma normComplexAb_exact : normComplexAb.Exact := normComplexAb.ab_exact_iff.2
  (show ∀ x, normMul x = 0 → ∃ y, normIncl y = x by decide)

lemma augComplexAb_exact : augComplexAb.Exact := augComplexAb.ab_exact_iff.2
  (show ∀ x, augF2 x = 0 → ∃ y, normMul y = x by decide)

lemma torComplexAb_exact : torComplexAb.Exact := torComplexAb.ab_exact_iff.2
  (show ∀ x, sndF2 x = 0 → ∃ y, inlF2 y = x by decide)

/-- The band is a kernel of `1 + σ` in presheaves (checked at the object). -/
def bandNatIsKernel : IsLimit (KernelFork.ofι bandNat bandNat_dNat) :=
  evaluationJointlyReflectsLimits _ fun k =>
    (isLimitMapConeForkEquiv' ((evaluation _ _).obj k) bandNat_dNat).symm
      normComplexAb_exact.fIsKernel

/-- The augmentation is a cokernel of `1 + σ` in presheaves (checked at the object). -/
def augNatIsCokernel : IsColimit (CokernelCofork.ofπ augNat dNat_augNat) :=
  evaluationJointlyReflectsColimits _ fun k =>
    (isColimitMapCoconeCoforkEquiv' ((evaluation _ _).obj k) dNat_augNat).symm
      augComplexAb_exact.gIsCokernel

/-- `T → T ⊕ K₀` is a kernel of the projection in presheaves (checked at the object). -/
def inlNatIsKernel : IsLimit (KernelFork.ofι inlNat inlNat_sndNat) :=
  evaluationJointlyReflectsLimits _ fun k =>
    (isLimitMapConeForkEquiv' ((evaluation _ _).obj k) inlNat_sndNat).symm
      torComplexAb_exact.fIsKernel

instance : Epi sndNat := by
  have : ∀ k, Epi (sndNat.app k) := fun _ => (AddCommGrpCat.epi_iff_surjective _).2
    (show Function.Surjective sndF2 by decide)
  exact NatTrans.epi_of_epi_app _

def regularGerbe : GroupStackExtension (⊥ : GrothendieckTopology (SingleObj CTwo))
    (toSheafBZTwo.obj trivF2) (toSheafBZTwo.obj trivF2) where
  obj₁ := toSheafBZTwo.obj regF2
  obj₀ := toSheafBZTwo.obj regF2
  d := toSheafBZTwo.map dNat
  band := toSheafBZTwo.map bandNat
  pr := toSheafBZTwo.map augNat
  band_d := by rw [← Functor.map_comp, bandNat_dNat, Functor.map_zero]
  d_pr := by rw [← Functor.map_comp, dNat_augNat, Functor.map_zero]
  isKernel := KernelFork.mapIsLimit _ bandNatIsKernel toSheafBZTwo
  isCokernel := CokernelCofork.mapIsColimit _ augNatIsCokernel toSheafBZTwo

/-- `ι : Z = F₂ ↪ T = F₂[ℤ/2]`, the norm `1 ↦ 1 + σ`. -/
abbrev iotaNorm : toSheafBZTwo.obj trivF2 ⟶ toSheafBZTwo.obj regF2 := toSheafBZTwo.map bandNat

/-- A `T`-torsor with square structure on the non-split gerbe `H = [F₂[ℤ/2] --(1+σ)--> F₂[ℤ/2]]`
on the one-object site `Bℤ/2` (band `Z = F₂`, coarse space `P = F₂`), with `T = F₂[ℤ/2]` and the
stabilizers acting through the injective norm `ι : F₂ ↪ F₂[ℤ/2]`, `1 ↦ 1 + σ` (the shape
`Z(G) ↪ T` of the source): `L₀ = T ⊕ K₀`, `T → L₀ → K₀` the split exact sequence, and
`d_L = (id, 1 + σ)`, which lifts `d = 1 + σ` and restricts to `ι` on the band. Its descent
`L'' = coker d_L ≅ F₂[ℤ/2]` is the non-split extension `0 → F₂ → F₂[ℤ/2] → F₂ → 0` of `P` by
`T/Z = F₂`. -/
def regularGerbeTorsor : regularGerbe.MultiplicativeTorsor iotaNorm where
  tot := toSheafBZTwo.obj regF2Sq
  incl := toSheafBZTwo.map inlNat
  proj := toSheafBZTwo.map sndNat
  incl_proj := by
    change toSheafBZTwo.map inlNat ≫ toSheafBZTwo.map sndNat = 0
    rw [← Functor.map_comp, inlNat_sndNat, Functor.map_zero]
  isKernel := KernelFork.mapIsLimit _ inlNatIsKernel toSheafBZTwo
  epi_proj := (show Epi (toSheafBZTwo.map sndNat) from inferInstance)
  lift := toSheafBZTwo.map liftNat
  lift_proj := by
    change toSheafBZTwo.map liftNat ≫ toSheafBZTwo.map sndNat = toSheafBZTwo.map dNat
    rw [← Functor.map_comp, liftNat_sndNat]
  band_lift := by
    change toSheafBZTwo.map bandNat ≫ toSheafBZTwo.map liftNat =
      toSheafBZTwo.map bandNat ≫ toSheafBZTwo.map inlNat
    rw [← Functor.map_comp, ← Functor.map_comp, bandNat_liftNat]

/-- The stabilizer map `ι` of `regularGerbeTorsor` is injective (a monomorphism of sheaves), as
`Z(G) ↪ T` in the source; so `d_L` is injective (`GerbeSanity.mono_lift`) and `L''` is a torsor. -/
instance mono_iotaNorm : Mono iotaNorm := by
  have : ∀ k, Mono (bandNat.app k) := fun _ => (AddCommGrpCat.mono_iff_injective _).2
    (show Function.Injective normIncl by decide)
  have : Mono bandNat := NatTrans.mono_of_mono_app _
  infer_instance

end RT.Witnesses.AlgebraicGeometry.Stack.BunG.Higgs.Gerbe
