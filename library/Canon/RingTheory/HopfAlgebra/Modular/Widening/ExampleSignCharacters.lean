import Canon.RingTheory.HopfAlgebra.Modular
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Canon.Lemmas.RingTheory.HopfAlgebra.GoodSubsemigroup


noncomputable section

namespace GoodBadSignExample

open CategoryTheory HopfAlgebra

abbrev SignAlgebra : Type := MonoidAlgebra ℚ ℤˣ

def sigma : SignAlgebra := MonoidAlgebra.of ℚ ℤˣ (-1)

theorem sigma_mul_sigma : sigma * sigma = 1 := by
  rw [sigma, ← map_mul, neg_one_mul, neg_neg, map_one]

def charRep (χ : SignAlgebra →ₐ[ℚ] ℚ) (V : Type) [AddCommGroup V] [Module ℚ V]
    [Module.Finite ℚ V] : FDRep ℚ SignAlgebra where
  carrier := V
  ρ := (Algebra.ofId ℚ (Module.End ℚ V)).comp χ

theorem charRep_ρ_apply (χ : SignAlgebra →ₐ[ℚ] ℚ) (V : Type) [AddCommGroup V] [Module ℚ V]
    [Module.Finite ℚ V] (a : SignAlgebra) (v : charRep χ V) : (charRep χ V).ρ a v = χ a • v :=
  Module.algebraMap_end_apply ℚ ℚ V (χ a) v

def sign : SignAlgebra →ₐ[ℚ] ℚ :=
  MonoidAlgebra.lift ℚ ℚ ℤˣ ((Int.castRingHom ℚ).toMonoidHom.comp (Units.coeHom ℤ))

theorem sign_sigma : sign sigma = -1 := by
  simp [sign, sigma]

theorem counit_sigma : Bialgebra.counitAlgHom ℚ SignAlgebra sigma = 1 := by
  simp [sigma, MonoidAlgebra.of_apply]

def sgnRep : FDRep ℚ SignAlgebra := charRep sign ℚ

def pivotalOne : PivotalElement ℚ SignAlgebra where
  val := 1
  isGroupLikeElem := IsGroupLikeElem.one
  antipode_antipode x := by
    rw [one_mul, antipode_one, mul_one]
    induction x using MonoidAlgebra.induction_on with
    | of m => simp [MonoidAlgebra.of_apply, MonoidAlgebra.antipode_single]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | smul r x hx => rw [map_smul, map_smul, hx]

def isoOfLinearEquiv {X Y : FDRep ℚ SignAlgebra} (e : X ≃ₗ[ℚ] Y)
    (h : ∀ a, e.toLinearMap ∘ₗ X.ρ a = Y.ρ a ∘ₗ e.toLinearMap) : X ≅ Y where
  hom := FDRep.Hom.mk e.toLinearMap h
  inv := FDRep.Hom.mk e.symm.toLinearMap fun a => LinearMap.ext fun y => e.injective (by
    have := LinearMap.congr_fun (h a) (e.symm y)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at this ⊢
    exact this.symm)
  hom_inv_id := FDRep.Hom.ext (LinearMap.ext fun x => e.symm_apply_apply x)
  inv_hom_id := FDRep.Hom.ext (LinearMap.ext fun y => e.apply_symm_apply y)

def linearEquivOfIso {X Y : FDRep ℚ SignAlgebra} (e : X ≅ Y) : X ≃ₗ[ℚ] Y :=
  LinearEquiv.ofLinearMap e.hom.toLinearMap e.inv.toLinearMap
    (congrArg FDRep.Hom.toLinearMap e.inv_hom_id) (congrArg FDRep.Hom.toLinearMap e.hom_inv_id)

def isoOfSubsingleton (X Y : FDRep ℚ SignAlgebra) [Subsingleton X] [Subsingleton Y] : X ≅ Y :=
  isoOfLinearEquiv (LinearEquiv.ofSubsingleton X Y) fun _ =>
    LinearMap.ext fun _ => Subsingleton.elim _ _

def prodIsoOfSubsingleton (X B : FDRep ℚ SignAlgebra) [Subsingleton B] : X.prod B ≅ X :=
  isoOfLinearEquiv (LinearEquiv.ofLinearMap (LinearMap.fst ℚ X B) (LinearMap.inl ℚ X B)
      (LinearMap.ext fun _ => rfl)
      (LinearMap.ext fun _ => Prod.ext rfl (Subsingleton.elim _ _)))
    fun _ => LinearMap.ext fun _ => rfl

theorem add_zero' (x : Hopf.RepSemiring.Carrier ℚ SignAlgebra) : x + 0 = x := by
  obtain ⟨X, rfl⟩ := FDRep.exists_classOf_eq x
  have : Subsingleton (FDRep.trivial (k := ℚ) (U := SignAlgebra) PUnit) :=
    inferInstanceAs (Subsingleton PUnit)
  exact (FDRep.classOf_eq_classOf_iff (X := X.prod (FDRep.trivial PUnit)) (Y := X)).2
    ⟨prodIsoOfSubsingleton _ _⟩

def charRepIso (χ : SignAlgebra →ₐ[ℚ] ℚ) {V W : Type} [AddCommGroup V] [Module ℚ V]
    [Module.Finite ℚ V] [AddCommGroup W] [Module ℚ W] [Module.Finite ℚ W] (e : V ≃ₗ[ℚ] W) :
    charRep χ V ≅ charRep χ W :=
  isoOfLinearEquiv e fun a => LinearMap.ext fun v => by
    change e (χ a • (v : V)) = (χ a • (e v : W))
    exact map_smul e (χ a) v

def charRepProdIso (χ : SignAlgebra →ₐ[ℚ] ℚ) (V W : Type) [AddCommGroup V] [Module ℚ V]
    [Module.Finite ℚ V] [AddCommGroup W] [Module ℚ W] [Module.Finite ℚ W] :
    charRep χ (V × W) ≅ (charRep χ V).prod (charRep χ W) :=
  isoOfLinearEquiv (LinearEquiv.refl ℚ (V × W)) fun a => LinearMap.ext fun p => by
    rfl

theorem toSkeleton_charRep_mem (χ : SignAlgebra →ₐ[ℚ] ℚ)
    {S : Set (Hopf.RepSemiring.Carrier ℚ SignAlgebra)} (h0 : 0 ∈ S)
    (h1 : (FDRep.classOf (charRep χ ℚ)) ∈ S)
    (hadd : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S) (V : Type) [AddCommGroup V] [Module ℚ V]
    [Module.Finite ℚ V] :
    (FDRep.classOf (charRep χ V)) ∈ S := by
  have key : ∀ n : ℕ, (FDRep.classOf (charRep χ (Fin n → ℚ))) ∈ S := by
    intro n
    induction n with
    | zero =>
      have : Subsingleton (charRep χ (Fin 0 → ℚ)) := inferInstanceAs (Subsingleton (Fin 0 → ℚ))
      have : Subsingleton (FDRep.trivial (k := ℚ) (U := SignAlgebra) PUnit) :=
        inferInstanceAs (Subsingleton PUnit)
      rwa [(FDRep.classOf_eq_classOf_iff (X := charRep χ (Fin 0 → ℚ))
        (Y := FDRep.trivial PUnit)).2 ⟨isoOfSubsingleton _ _⟩]
    | succ n ih =>
      have h := (FDRep.classOf_eq_classOf_iff (X := charRep χ (Fin (n + 1) → ℚ))
        (Y := (charRep χ ℚ).prod (charRep χ (Fin n → ℚ)))).2
        ⟨charRepIso χ (Fin.consLinearEquiv ℚ fun _ => ℚ).symm ≪≫ charRepProdIso χ _ _⟩
      rw [h]
      exact hadd _ h1 _ ih
  rw [(FDRep.classOf_eq_classOf_iff (X := charRep χ V)
    (Y := charRep χ (Fin (Module.finrank ℚ V) → ℚ))).2
    ⟨charRepIso χ (LinearEquiv.ofFinrankEq _ _ (by simp))⟩]
  exact key _

theorem ρ_apply_of_ρ_sigma {X : FDRep ℚ SignAlgebra} (χ : SignAlgebra →ₐ[ℚ] ℚ) {v : X}
    (h : X.ρ sigma v = χ sigma • v) (a : SignAlgebra) : X.ρ a v = χ a • v := by
  induction a using MonoidAlgebra.induction_on with
  | of m =>
    rcases Int.units_eq_one_or m with rfl | rfl
    · simp only [map_one, Module.End.one_apply, one_smul]
    · exact h
  | add x y hx hy => rw [map_add, LinearMap.add_apply, hx, hy, map_add, add_smul]
  | smul r x hx => rw [map_smul, LinearMap.smul_apply, hx, map_smul, smul_eq_mul, mul_smul]

theorem ρ_sigma_sigma (X : FDRep ℚ SignAlgebra) (v : X) : X.ρ sigma (X.ρ sigma v) = v := by
  rw [← Module.End.mul_apply, ← map_mul, sigma_mul_sigma, map_one, Module.End.one_apply]

theorem ρ_sigma_comm (X : FDRep ℚ SignAlgebra) (a : SignAlgebra) (v : X) :
    X.ρ sigma (X.ρ a v) = X.ρ a (X.ρ sigma v) := by
  rw [← Module.End.mul_apply, ← map_mul, mul_comm, map_mul, Module.End.mul_apply]

def plusSpace (X : FDRep ℚ SignAlgebra) : Submodule ℚ X := LinearMap.ker (X.ρ sigma - 1)

def minusSpace (X : FDRep ℚ SignAlgebra) : Submodule ℚ X := LinearMap.ker (X.ρ sigma + 1)

theorem mem_plusSpace {X : FDRep ℚ SignAlgebra} {v : X} :
    v ∈ plusSpace X ↔ X.ρ sigma v = v := by
  simp [plusSpace, sub_eq_zero]

theorem mem_minusSpace {X : FDRep ℚ SignAlgebra} {v : X} :
    v ∈ minusSpace X ↔ X.ρ sigma v = -v := by
  simp [minusSpace, add_eq_zero_iff_eq_neg]

def plusProj (X : FDRep ℚ SignAlgebra) : X →ₗ[ℚ] plusSpace X :=
  LinearMap.codRestrict _ ((1 / 2 : ℚ) • (LinearMap.id + X.ρ sigma)) fun v => by
    rw [mem_plusSpace]
    simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply]
    rw [map_smul, map_add, ρ_sigma_sigma, add_comm]

def minusProj (X : FDRep ℚ SignAlgebra) : X →ₗ[ℚ] minusSpace X :=
  LinearMap.codRestrict _ ((1 / 2 : ℚ) • (LinearMap.id - X.ρ sigma)) fun v => by
    rw [mem_minusSpace]
    simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply]
    rw [map_smul, map_sub, ρ_sigma_sigma, ← smul_neg, neg_sub]

theorem plusProj_apply (X : FDRep ℚ SignAlgebra) (v : X) :
    (plusProj X v : X) = (1 / 2 : ℚ) • (v + X.ρ sigma v) := rfl

theorem minusProj_apply (X : FDRep ℚ SignAlgebra) (v : X) :
    (minusProj X v : X) = (1 / 2 : ℚ) • (v - X.ρ sigma v) := rfl

def splitEquiv (X : FDRep ℚ SignAlgebra) : X ≃ₗ[ℚ] plusSpace X × minusSpace X :=
  LinearEquiv.ofLinearMap ((plusProj X).prod (minusProj X))
    ((plusSpace X).subtype.coprod (minusSpace X).subtype)
    (LinearMap.ext fun p => by
      obtain ⟨⟨u, hu⟩, ⟨w, hw⟩⟩ := p
      rw [mem_plusSpace] at hu
      rw [mem_minusSpace] at hw
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
      · show (plusProj X (u + w) : X) = u
        rw [plusProj_apply, map_add, hu, hw]
        module
      · show (minusProj X (u + w) : X) = w
        rw [minusProj_apply, map_add, hu, hw]
        module)
    (LinearMap.ext fun v => by
      show (plusProj X v : X) + (minusProj X v : X) = v
      rw [plusProj_apply, minusProj_apply]
      module)

theorem plusProj_ρ (X : FDRep ℚ SignAlgebra) (a : SignAlgebra) (v : X) :
    (plusProj X (X.ρ a v) : X) = Bialgebra.counitAlgHom ℚ SignAlgebra a • (plusProj X v : X) := by
  have he : X.ρ sigma (plusProj X v : X) =
      Bialgebra.counitAlgHom ℚ SignAlgebra sigma • (plusProj X v : X) := by
    rw [counit_sigma, one_smul]; exact mem_plusSpace.1 (plusProj X v).2
  rw [← ρ_apply_of_ρ_sigma _ he a, plusProj_apply, plusProj_apply, map_smul, map_add,
    ρ_sigma_comm]

theorem minusProj_ρ (X : FDRep ℚ SignAlgebra) (a : SignAlgebra) (v : X) :
    (minusProj X (X.ρ a v) : X) = sign a • (minusProj X v : X) := by
  have he : X.ρ sigma (minusProj X v : X) = sign sigma • (minusProj X v : X) := by
    rw [sign_sigma, neg_one_smul]; exact mem_minusSpace.1 (minusProj X v).2
  rw [← ρ_apply_of_ρ_sigma _ he a, minusProj_apply, minusProj_apply, map_smul, map_sub,
    ρ_sigma_comm]

def splitIso (X : FDRep ℚ SignAlgebra) :
    X ≅ (charRep (Bialgebra.counitAlgHom ℚ SignAlgebra) (plusSpace X)).prod
      (charRep sign (minusSpace X)) :=
  isoOfLinearEquiv (splitEquiv X) fun a => LinearMap.ext fun v =>
    Prod.ext (Subtype.ext (by
      show (plusProj X (X.ρ a v) : X) = Subtype.val (p := fun x => x ∈ plusSpace X)
        ((charRep (Bialgebra.counitAlgHom ℚ SignAlgebra) (plusSpace X)).ρ a (plusProj X v))
      rw [plusProj_ρ]
      rfl))
      (Subtype.ext (by
      show (minusProj X (X.ρ a v) : X) = Subtype.val (p := fun x => x ∈ minusSpace X)
        ((charRep sign (minusSpace X)).ρ a (minusProj X v))
      rw [minusProj_ρ]
      rfl))

theorem toSkeleton_eq_add (X : FDRep ℚ SignAlgebra) :
    (FDRep.classOf X) =
      (show Hopf.RepSemiring.Carrier ℚ SignAlgebra from
        FDRep.classOf (charRep (Bialgebra.counitAlgHom ℚ SignAlgebra) (plusSpace X))) +
        (show Hopf.RepSemiring.Carrier ℚ SignAlgebra from
          FDRep.classOf (charRep sign (minusSpace X))) :=
  (FDRep.classOf_eq_classOf_iff (X := X) (Y := _)).2 ⟨splitIso X⟩

theorem quantumDimension_pivotalOne (X : FDRep ℚ SignAlgebra) :
    FDRep.quantumTrace pivotalOne (𝟙 X) = Module.finrank ℚ X := by
  show LinearMap.trace ℚ X (X.ρ 1 ∘ₗ LinearMap.id) = _
  rw [map_one, LinearMap.comp_id, LinearMap.trace_one]

theorem isSimpleModule_charRep (χ : SignAlgebra →ₐ[ℚ] ℚ) :
    letI := Module.compHom (charRep χ ℚ) (charRep χ ℚ).ρ.toRingHom
    IsSimpleModule SignAlgebra (charRep χ ℚ) := by
  let _ := Module.compHom (charRep χ ℚ) (charRep χ ℚ).ρ.toRingHom
  let e : charRep χ ℚ ≃ₗ[ℚ] ℚ := LinearEquiv.refl ℚ ℚ
  have hsmul (c : ℚ) (x : charRep χ ℚ) : algebraMap ℚ SignAlgebra c • x = c • x := by
    show (charRep χ ℚ).ρ (algebraMap ℚ SignAlgebra c) x = c • x
    rw [charRep_ρ_apply, AlgHom.commutes]
    rfl
  refine { exists_pair_ne := ⟨⊥, ⊤, fun h => ?_⟩, eq_bot_or_eq_top := fun p => ?_ }
  · have h1 : e.symm 1 ∈ (⊤ : Submodule SignAlgebra (charRep χ ℚ)) := Submodule.mem_top
    rw [← h, Submodule.mem_bot] at h1
    exact one_ne_zero (e.symm.injective (h1.trans (map_zero e.symm).symm))
  · by_cases hp : p = ⊥
    · exact Or.inl hp
    · refine Or.inr (Submodule.eq_top_iff'.2 fun y => ?_)
      obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp
      have hx0' : e x ≠ 0 := fun h => hx0 (e.injective (h.trans (map_zero e).symm))
      have hy := p.smul_mem (algebraMap ℚ SignAlgebra (e y * (e x)⁻¹)) hx
      rw [hsmul] at hy
      convert hy using 1
      apply e.injective
      rw [map_smul, smul_eq_mul, inv_mul_cancel_right₀ hx0']

theorem isGood_charRep (χ : SignAlgebra →ₐ[ℚ] ℚ) : (charRep χ ℚ).IsGood pivotalOne :=
  ⟨isSimpleModule_charRep χ, by
    rw [quantumDimension_pivotalOne]
    show ((Module.finrank ℚ ℚ : ℕ) : ℚ) ≠ 0
    rw [Module.finrank_self, Nat.cast_one]
    exact one_ne_zero⟩

theorem toSkeleton_eq_charRep_of_eigen {Z : FDRep ℚ SignAlgebra} (χ : SignAlgebra →ₐ[ℚ] ℚ)
    (hs : letI := Module.compHom Z Z.ρ.toRingHom; IsSimpleModule SignAlgebra Z) {v : Z}
    (hv : v ≠ 0) (h : ∀ a, Z.ρ a v = χ a • v) :
    (FDRep.classOf Z) = FDRep.classOf (charRep χ ℚ) := by
  let _ := Module.compHom Z Z.ρ.toRingHom
  have : IsSimpleModule SignAlgebra Z := hs
  have hspan (w : Z) : ∃ b : SignAlgebra, Z.ρ b v = w := by
    have hw : w ∈ Submodule.span SignAlgebra {v} := by
      rw [IsSimpleModule.span_singleton_eq_top SignAlgebra hv]; trivial
    exact Submodule.mem_span_singleton.1 hw
  have h1 : Module.finrank ℚ Z = 1 := (finrank_eq_one_iff_of_nonzero' v hv).2 fun w => by
    obtain ⟨b, rfl⟩ := hspan w
    exact ⟨χ b, (h b).symm⟩
  have hZ (a : SignAlgebra) (w : Z) : Z.ρ a w = χ a • w := by
    obtain ⟨b, rfl⟩ := hspan w
    rw [← Module.End.mul_apply, ← map_mul, h, h, map_mul, mul_smul]
  exact (FDRep.classOf_eq_classOf_iff (X := Z) (Y := charRep χ ℚ)).2
    ⟨isoOfLinearEquiv (Y := charRep χ Z) (LinearEquiv.refl ℚ Z) (fun a => LinearMap.ext fun w => by
        show Z.ρ a w = (charRep χ Z).ρ a w
        rw [hZ]
        rfl) ≪≫
      charRepIso χ (LinearEquiv.ofFinrankEq _ _ (by rw [h1, Module.finrank_self]))⟩

theorem toSkeleton_eq_of_isSimple {Z : FDRep ℚ SignAlgebra}
    (hs : letI := Module.compHom Z Z.ρ.toRingHom; IsSimpleModule SignAlgebra Z) :
    (FDRep.classOf Z) = FDRep.classOf (FDRep.trivial ℚ) ∨
      (FDRep.classOf Z) = FDRep.classOf sgnRep := by
  let _ := Module.compHom Z Z.ρ.toRingHom
  have : IsSimpleModule SignAlgebra Z := hs
  have : Nontrivial Z := IsSimpleModule.nontrivial SignAlgebra Z
  obtain ⟨v, hv⟩ := exists_ne (0 : Z)
  by_cases hw : v + Z.ρ sigma v = 0
  · right
    refine toSkeleton_eq_charRep_of_eigen sign hs hv (ρ_apply_of_ρ_sigma sign ?_)
    rw [sign_sigma, neg_one_smul]
    exact eq_neg_of_add_eq_zero_right hw
  · left
    refine toSkeleton_eq_charRep_of_eigen (Bialgebra.counitAlgHom ℚ SignAlgebra) hs hw
      (ρ_apply_of_ρ_sigma _ ?_)
    rw [counit_sigma, one_smul, map_add, ρ_sigma_sigma, add_comm]

theorem zero_mem_badPart {R : Set (Hopf.RepSemiring.Carrier ℚ SignAlgebra)} (h0 : 0 ∈ R) :
    0 ∈ RepresentationSemiring.badPart pivotalOne R := by
  refine ⟨h0, fun X hX f => ?_⟩
  obtain ⟨e⟩ := (FDRep.classOf_eq_classOf_iff (X := X) (Y := FDRep.trivial PUnit)).1 hX
  have : Subsingleton (FDRep.trivial (k := ℚ) (U := SignAlgebra) PUnit) :=
    inferInstanceAs (Subsingleton PUnit)
  have : Subsingleton X := (linearEquivOfIso e).toEquiv.subsingleton
  have hf : X.ρ pivotalOne.val ∘ₗ f.toLinearMap = 0 := LinearMap.ext fun _ => Subsingleton.elim _ _
  rw [FDRep.quantumTrace, hf, map_zero]

theorem eq_zero_of_mem_badPart {R : Set (Hopf.RepSemiring.Carrier ℚ SignAlgebra)}
    {y : Hopf.RepSemiring.Carrier ℚ SignAlgebra}
    (hy : y ∈ RepresentationSemiring.badPart pivotalOne R) : y = 0 := by
  obtain ⟨X, rfl⟩ := FDRep.exists_classOf_eq y
  have h := hy.2 X rfl (𝟙 X)
  have hd : Module.finrank ℚ X = 0 := by
    have h' : ((Module.finrank ℚ X : ℕ) : ℚ) = 0 := (quantumDimension_pivotalOne X).symm.trans h
    exact_mod_cast h'
  have : Subsingleton X := Module.finrank_zero_iff.1 hd
  have : Subsingleton (FDRep.trivial (k := ℚ) (U := SignAlgebra) PUnit) :=
    inferInstanceAs (Subsingleton PUnit)
  exact (FDRep.classOf_eq_classOf_iff (X := X) (Y := FDRep.trivial PUnit)).2
    ⟨isoOfSubsingleton _ _⟩

open Classical in
def signLabels : Finset (FDRep ℚ SignAlgebra) := {FDRep.trivial ℚ, sgnRep}

theorem hasGoodBadDecomposition_signLabels : HasGoodBadDecomposition pivotalOne signLabels := by
  classical
  have hmemL (a : FDRep ℚ SignAlgebra) (ha : a ∈ signLabels) :
      (FDRep.classOf a) ∈
        RepresentationSemiring.closure signLabels :=
    Set.mem_sInter.2 fun _ hS => hS.2.2.1 a ha
  have h1L : FDRep.trivial ℚ ∈ signLabels := Finset.mem_insert_self _ _
  have hsL : sgnRep ∈ signLabels := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hG (χ : SignAlgebra →ₐ[ℚ] ℚ) (hχ : charRep χ ℚ ∈ signLabels) :
      (FDRep.classOf (charRep χ ℚ)) ∈
        (insert 0 (RepresentationSemiring.goodSubsemigroup pivotalOne (RepresentationSemiring.closure signLabels) : Set (Hopf.RepSemiring.Carrier ℚ SignAlgebra))) :=
    by rw [RepresentationSemiring.insert_zero_goodSubsemigroup]; exact Set.mem_sInter.2 fun _ hS => hS.2.1 _ (isGood_charRep χ) (hmemL _ hχ)
  have h0G : (0 : Hopf.RepSemiring.Carrier ℚ SignAlgebra) ∈
      (insert 0 (RepresentationSemiring.goodSubsemigroup pivotalOne (RepresentationSemiring.closure signLabels) : Set (Hopf.RepSemiring.Carrier ℚ SignAlgebra))) :=
    by rw [RepresentationSemiring.insert_zero_goodSubsemigroup]; exact Set.mem_sInter.2 fun _ hS => hS.1
  have haddG : ∀ x ∈ (insert 0 (RepresentationSemiring.goodSubsemigroup pivotalOne
      (RepresentationSemiring.closure signLabels) : Set (Hopf.RepSemiring.Carrier ℚ SignAlgebra))), ∀ y ∈ (insert 0 (RepresentationSemiring.goodSubsemigroup
        pivotalOne (RepresentationSemiring.closure signLabels) : Set (Hopf.RepSemiring.Carrier ℚ SignAlgebra))), x + y ∈
          (insert 0 (RepresentationSemiring.goodSubsemigroup pivotalOne (RepresentationSemiring.closure signLabels) : Set (Hopf.RepSemiring.Carrier ℚ SignAlgebra))) :=
    by
      rw [RepresentationSemiring.insert_zero_goodSubsemigroup]
      exact fun x hx y hy => Set.mem_sInter.2 fun S hS =>
        hS.2.2 x (Set.mem_sInter.1 hx S hS) y (Set.mem_sInter.1 hy S hS)
  have h1G := hG (Bialgebra.counitAlgHom ℚ SignAlgebra) h1L
  have hsG := hG sign hsL
  have h0R : (0 : Hopf.RepSemiring.Carrier ℚ SignAlgebra) ∈
      RepresentationSemiring.closure signLabels := Set.mem_sInter.2 fun _ hS => hS.1
  have hins := RepresentationSemiring.insert_zero_goodSubsemigroup pivotalOne
    (RepresentationSemiring.closure signLabels)
  rw [hins] at h1G hsG h0G haddG
  rw [HasGoodBadDecomposition, hins]
  refine ⟨Set.Subset.antisymm (fun y hy => Set.mem_sInter.2 fun S hS =>
      Set.mem_sInter.1 hy S ⟨hS.1, fun Z hZ _ => ?_, hS.2.2⟩)
    (fun y hy => Set.mem_sInter.1 hy _ ⟨h0G, fun a ha => ?_, haddG⟩),
    fun x _ => ⟨(x, 0), ⟨?_, zero_mem_badPart h0R, (add_zero' x).symm⟩, ?_⟩⟩
  · rcases toSkeleton_eq_of_isSimple hZ.1 with h | h
    · rw [h]; exact hS.2.1 _ h1L
    · rw [h]; exact hS.2.1 _ hsL
  · rcases Finset.mem_insert.1 ha with rfl | ha
    · exact h1G
    · rw [Finset.mem_singleton.1 ha]; exact hsG
  · obtain ⟨X, rfl⟩ := FDRep.exists_classOf_eq x
    show (FDRep.classOf X) ∈ _
    rw [toSkeleton_eq_add X]
    exact haddG _ (toSkeleton_charRep_mem _ h0G h1G haddG _) _
      (toSkeleton_charRep_mem _ h0G hsG haddG _)
  · rintro ⟨p₁, p₂⟩ ⟨-, hp₂, hxp⟩
    obtain rfl := eq_zero_of_mem_badPart hp₂
    rw [add_zero'] at hxp
    rw [hxp]

def trivialRibbon : RibbonStructure ℚ SignAlgebra where
  rMatrix := 1
  isUnit_rMatrix := isUnit_one
  comul_comm x := by
    rw [mul_one, one_mul]
    induction x using MonoidAlgebra.induction_on with
    | of m =>
      rw [(MonoidAlgebra.isGroupLikeElem_of (R := ℚ) m).comul_eq_tmul_self,
        Algebra.TensorProduct.comm_tmul]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | smul r x hx => rw [map_smul, map_smul, hx]
  comul_map_left := by rw [map_one, map_one, map_one, one_mul]
  comul_map_right := by rw [map_one, map_one, map_one, one_mul]
  ribbon := 1
  ribbon_mul_comm x := by rw [Units.val_one, one_mul, mul_one]
  antipode_ribbon := by rw [Units.val_one, antipode_one]
  comul_ribbon := by
    simp only [Units.val_one, Bialgebra.comul_one, map_one, mul_one]
    exact Algebra.TensorProduct.one_def
  pivotal := pivotalOne
  pivotal_mul_ribbon := by
    show (1 : SignAlgebra) * ((1 : SignAlgebraˣ) : SignAlgebra) = _
    rw [map_one, Algebra.TensorProduct.one_def, TensorProduct.map_tmul, LinearMap.mul'_apply,
      antipode_one, LinearMap.id_apply, Units.val_one, mul_one]

theorem hasGoodBadDecomposition_trivialRibbon :
    HasGoodBadDecomposition trivialRibbon.pivotal signLabels :=
  hasGoodBadDecomposition_signLabels

theorem trivial_ne_sgnRep :
    (FDRep.classOf (FDRep.trivial ℚ)) ≠ FDRep.classOf sgnRep := by
  intro h
  obtain ⟨e⟩ := (FDRep.classOf_eq_classOf_iff
    (X := FDRep.trivial (k := ℚ) (U := SignAlgebra) ℚ) (Y := sgnRep)).1 h
  have hc := LinearMap.congr_fun (e.hom.comm sigma) (1 : ℚ)
  change e.hom.toLinearMap (Bialgebra.counitAlgHom ℚ SignAlgebra sigma • (1 : ℚ)) =
    sign sigma • (e.hom.toLinearMap (1 : ℚ) : ℚ) at hc
  rw [counit_sigma, sign_sigma, one_smul, neg_one_smul] at hc
  have hq : ∀ y : ℚ, y = -y → y = 0 := fun y hy => by linarith
  have h1 := hq _ hc
  have h2 : (e.hom ≫ e.inv).toLinearMap (1 : ℚ) = (1 : ℚ) := by rw [e.hom_inv_id]; rfl
  change e.inv.toLinearMap (e.hom.toLinearMap (1 : ℚ)) = (1 : ℚ) at h2
  rw [h1] at h2
  have h3 : (0 : ℚ) = 1 := (map_zero e.inv.toLinearMap).symm.trans h2
  norm_num at h3

theorem card_signLabels : signLabels.card = 2 := by
  classical
  rw [signLabels, Finset.card_pair]
  exact fun h => trivial_ne_sgnRep
    (congrArg (fun X => (FDRep.classOf X)) h)

theorem sgnRep_ne_zero :
    (show Hopf.RepSemiring.Carrier ℚ SignAlgebra from FDRep.classOf sgnRep) ≠ 0 := by
  intro h
  obtain ⟨e⟩ := (FDRep.classOf_eq_classOf_iff (X := sgnRep) (Y := FDRep.trivial PUnit)).1 h
  have : Subsingleton (FDRep.trivial (k := ℚ) (U := SignAlgebra) PUnit) :=
    inferInstanceAs (Subsingleton PUnit)
  have : Subsingleton sgnRep := (linearEquivOfIso e).toEquiv.subsingleton
  have h3 : (0 : ℚ) = 1 := Subsingleton.elim (α := sgnRep) (0 : ℚ) (1 : ℚ)
  norm_num at h3

theorem sgnRep_mem_goodPart : (FDRep.classOf sgnRep) ∈
    (insert 0 (RepresentationSemiring.goodSubsemigroup pivotalOne (RepresentationSemiring.closure signLabels) : Set _)) := by
  classical
  rw [hasGoodBadDecomposition_signLabels.1]
  exact Set.mem_sInter.2 fun _ hS =>
    hS.2.1 _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))

theorem trivial_eq_charRep (V : Type) [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V] :
    FDRep.trivial (k := ℚ) (U := SignAlgebra) V =
      charRep (Bialgebra.counitAlgHom ℚ SignAlgebra) V := rfl

theorem trace_sigma_eq_of_iso {X Y : FDRep ℚ SignAlgebra} (e : X ≅ Y) :
    LinearMap.trace ℚ X (X.ρ sigma) = LinearMap.trace ℚ Y (Y.ρ sigma) := by
  rw [← LinearMap.trace_conj' (X.ρ sigma) (linearEquivOfIso e)]
  congr 1
  refine LinearMap.ext fun y => ?_
  have hc := LinearMap.congr_fun (e.hom.comm sigma) (e.inv.toLinearMap y)
  have hi : e.hom.toLinearMap (e.inv.toLinearMap y) = y :=
    LinearMap.congr_fun (congrArg FDRep.Hom.toLinearMap e.inv_hom_id) y
  simp only [LinearMap.comp_apply] at hc
  rw [hi] at hc
  rw [LinearEquiv.conj_apply]
  exact hc

theorem trace_charRep (χ : SignAlgebra →ₐ[ℚ] ℚ) (V : Type) [AddCommGroup V] [Module ℚ V]
    [Module.Finite ℚ V] (a : SignAlgebra) :
    LinearMap.trace ℚ (charRep χ V) ((charRep χ V).ρ a) =
      χ a * Module.finrank ℚ (charRep χ V) := by
  have h : (charRep χ V).ρ a = χ a • LinearMap.id := LinearMap.ext fun v => charRep_ρ_apply χ V a v
  rw [h, map_smul, LinearMap.trace_id, smul_eq_mul]

theorem finrank_charRep_self (χ : SignAlgebra →ₐ[ℚ] ℚ) :
    Module.finrank ℚ (charRep χ ℚ) = 1 := Module.finrank_self ℚ

theorem trace_prod (X Y : FDRep ℚ SignAlgebra) :
    LinearMap.trace ℚ (X.prod Y) ((X.prod Y).ρ sigma) =
      LinearMap.trace ℚ X (X.ρ sigma) + LinearMap.trace ℚ Y (Y.ρ sigma) :=
  LinearMap.trace_prodMap' (X.ρ sigma) (Y.ρ sigma)

theorem tensor_ρ_sigma (X Y : FDRep ℚ SignAlgebra) :
    (X.tensor Y).ρ sigma = TensorProduct.map (X.ρ sigma) (Y.ρ sigma) := by
  have hg : IsGroupLikeElem ℚ sigma := MonoidAlgebra.isGroupLikeElem_of _
  show Module.endTensorEndAlgHom (R := ℚ) (S := ℚ) (A := ℚ)
    (Algebra.TensorProduct.map X.ρ Y.ρ (Bialgebra.comulAlgHom ℚ SignAlgebra sigma)) = _
  rw [Bialgebra.comulAlgHom_apply, hg.comul_eq_tmul_self, Algebra.TensorProduct.map_tmul]
  refine TensorProduct.ext' fun x y => ?_
  simp only [Module.endTensorEndAlgHom_apply, TensorProduct.AlgebraTensorModule.map_tmul,
    TensorProduct.map_tmul]

theorem trace_tensor (X Y : FDRep ℚ SignAlgebra) :
    LinearMap.trace ℚ (X.tensor Y) ((X.tensor Y).ρ sigma) =
      LinearMap.trace ℚ X (X.ρ sigma) * LinearMap.trace ℚ Y (Y.ρ sigma) := by
  rw [tensor_ρ_sigma]
  exact LinearMap.trace_tensorProduct' (X.ρ sigma) (Y.ρ sigma)

def regRep : FDRep ℚ SignAlgebra := (FDRep.trivial ℚ).prod sgnRep

open Classical in
def nearMissLabels : Finset (FDRep ℚ SignAlgebra) := {FDRep.trivial ℚ, regRep}

theorem trace_sigma_nonneg_of_mem_closure {x : Hopf.RepSemiring.Carrier ℚ SignAlgebra}
    (hx : x ∈ RepresentationSemiring.closure nearMissLabels) (X : FDRep ℚ SignAlgebra)
    (hX : (FDRep.classOf X) = x) :
    0 ≤ LinearMap.trace ℚ X (X.ρ sigma) := by
  classical
  have hch (χ : SignAlgebra →ₐ[ℚ] ℚ) (hχ : 0 ≤ χ sigma) (V : Type) [AddCommGroup V]
      [Module ℚ V] [Module.Finite ℚ V] (X : FDRep ℚ SignAlgebra) (e : X ≅ charRep χ V) :
      0 ≤ LinearMap.trace ℚ X (X.ρ sigma) := by
    rw [trace_sigma_eq_of_iso e, trace_charRep]
    exact mul_nonneg hχ (Nat.cast_nonneg _)
  have hε : 0 ≤ Bialgebra.counitAlgHom ℚ SignAlgebra sigma := by
    rw [counit_sigma]; exact zero_le_one
  refine Set.mem_sInter.1 hx {x : Hopf.RepSemiring.Carrier ℚ SignAlgebra |
      ∀ X : FDRep ℚ SignAlgebra,
      (FDRep.classOf X) = x →
        0 ≤ LinearMap.trace ℚ X (X.ρ sigma)} ⟨?_, ?_, ?_, ?_, ?_⟩ X hX
  · intro X hX
    obtain ⟨e⟩ := (FDRep.classOf_eq_classOf_iff (X := X) (Y := FDRep.trivial PUnit)).1 hX
    exact hch _ hε PUnit X e
  · intro X hX
    obtain ⟨e⟩ := (FDRep.classOf_eq_classOf_iff (X := X) (Y := FDRep.trivial ℚ)).1 hX
    exact hch _ hε ℚ X e
  · intro a ha X hX
    obtain ⟨e⟩ := (FDRep.classOf_eq_classOf_iff (X := X) (Y := a)).1 hX
    rcases Finset.mem_insert.1 ha with rfl | ha
    · exact hch _ hε ℚ X e
    · rw [Finset.mem_singleton.1 ha] at e
      rw [trace_sigma_eq_of_iso e, regRep, trace_prod, trivial_eq_charRep, sgnRep, trace_charRep,
        trace_charRep, counit_sigma, sign_sigma, finrank_charRep_self, finrank_charRep_self]
      norm_num
  · intro x hx y hy X hX
    obtain ⟨A, rfl⟩ := FDRep.exists_classOf_eq x
    obtain ⟨B, rfl⟩ := FDRep.exists_classOf_eq y
    obtain ⟨e⟩ := (FDRep.classOf_eq_classOf_iff (X := X) (Y := A.prod B)).1 hX
    rw [trace_sigma_eq_of_iso e, trace_prod]
    exact add_nonneg (hx A rfl) (hy B rfl)
  · intro x hx y hy X hX
    obtain ⟨A, rfl⟩ := FDRep.exists_classOf_eq x
    obtain ⟨B, rfl⟩ := FDRep.exists_classOf_eq y
    obtain ⟨e⟩ := (FDRep.classOf_eq_classOf_iff (X := X) (Y := A.tensor B)).1 hX
    rw [trace_sigma_eq_of_iso e, trace_tensor]
    exact mul_nonneg (hx A rfl) (hy B rfl)

def traceEqDim : Set (Hopf.RepSemiring.Carrier ℚ SignAlgebra) :=
  {x | ∀ X : FDRep ℚ SignAlgebra, (FDRep.classOf X) = x →
    LinearMap.trace ℚ X (X.ρ sigma) = Module.finrank ℚ X}

theorem not_hasGoodBadDecomposition_nearMissLabels :
    ¬ HasGoodBadDecomposition pivotalOne nearMissLabels := by
  classical
  intro h
  have hreg : (FDRep.classOf regRep) ∈
      (insert 0 (RepresentationSemiring.goodSubsemigroup pivotalOne
        (RepresentationSemiring.closure nearMissLabels) : Set _)) := by
    rw [h.1]
    exact Set.mem_sInter.2 fun _ hS =>
      hS.2.1 _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have h0 : (0 : Hopf.RepSemiring.Carrier ℚ SignAlgebra) ∈ traceEqDim := by
    refine fun X hX => ?_
    obtain ⟨e⟩ := (FDRep.classOf_eq_classOf_iff (X := X) (Y := FDRep.trivial PUnit)).1 hX
    have : Subsingleton (FDRep.trivial (k := ℚ) (U := SignAlgebra) PUnit) :=
      inferInstanceAs (Subsingleton PUnit)
    have : Subsingleton X := (linearEquivOfIso e).toEquiv.subsingleton
    have hρ : X.ρ sigma = 0 := LinearMap.ext fun _ => Subsingleton.elim _ _
    rw [hρ, map_zero, Module.finrank_zero_of_subsingleton, Nat.cast_zero]
  have hgood : ∀ Z : FDRep ℚ SignAlgebra, Z.IsGood pivotalOne →
      (FDRep.classOf Z) ∈
        RepresentationSemiring.closure nearMissLabels →
      (FDRep.classOf Z) ∈ traceEqDim := by
    refine fun Z hZ hZR X hX => ?_
    rcases toSkeleton_eq_of_isSimple hZ.1 with h' | h'
    · obtain ⟨e⟩ := (FDRep.classOf_eq_classOf_iff (X := X) (Y := FDRep.trivial ℚ)).1 (hX.trans h')
      rw [trace_sigma_eq_of_iso e, (linearEquivOfIso e).finrank_eq, trivial_eq_charRep,
        trace_charRep, counit_sigma, one_mul]
    · exfalso
      have hs := trace_sigma_nonneg_of_mem_closure (h' ▸ hZR) sgnRep rfl
      rw [sgnRep, trace_charRep, sign_sigma, finrank_charRep_self] at hs
      norm_num at hs
  have hadd : ∀ x ∈ traceEqDim, ∀ y ∈ traceEqDim, x + y ∈ traceEqDim := by
    refine fun x hx y hy X hX => ?_
    obtain ⟨A, rfl⟩ := FDRep.exists_classOf_eq x
    obtain ⟨B, rfl⟩ := FDRep.exists_classOf_eq y
    obtain ⟨e⟩ := (FDRep.classOf_eq_classOf_iff (X := X) (Y := A.prod B)).1 hX
    rw [trace_sigma_eq_of_iso e, trace_prod, hx A rfl, hy B rfl, (linearEquivOfIso e).finrank_eq]
    show _ = ((Module.finrank ℚ (A × B) : ℕ) : ℚ)
    rw [Module.finrank_prod, Nat.cast_add]
  rw [RepresentationSemiring.insert_zero_goodSubsemigroup] at hreg
  have key := Set.mem_sInter.1 hreg _ ⟨h0, hgood, hadd⟩ regRep rfl
  have h2 : Module.finrank ℚ regRep = 2 := by
    show Module.finrank ℚ (ℚ × ℚ) = 2
    simp
  rw [h2, regRep, trace_prod, trivial_eq_charRep, sgnRep, trace_charRep, trace_charRep,
    counit_sigma, sign_sigma, finrank_charRep_self, finrank_charRep_self] at key
  norm_num at key

end GoodBadSignExample
