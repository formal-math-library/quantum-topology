import Canon.AlgebraicGeometry.DModule.Holonomic.DerivedCategory
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.Ring.Limits
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.Topology.Sheaves.SheafOfFunctions
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.FiniteLength
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Data.Complex.Basic

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace

namespace RT.Witnesses.AlgebraicGeometry.DModule.Holonomic.DerivedCategory

/-- The one-point space. -/
abbrev pt : TopCat.{0} := TopCat.of PUnit.{1}

/-- An open of the point containing a point is `⊤`. -/
theorem top_le_of_mem {U : Opens pt} {x : pt} (h : x ∈ U) : (⊤ : Opens pt) ≤ U :=
  fun y _ => by rwa [Subsingleton.elim y x]

theorem mem_top : (PUnit.unit : pt) ∈ (⊤ : Opens pt) := Set.mem_univ _

instance : Unique ↥(⊤ : Opens pt) where
  default := ⟨PUnit.unit, mem_top⟩
  uniq _ := Subtype.ext (Subsingleton.elim _ _)

section Point

variable (R : Type) [Ring R]

/-- The presheaf of rings `U ↦ (U → R)` on the point. -/
def ringPre : (Opens pt)ᵒᵖ ⥤ RingCat.{0} where
  obj U := RingCat.of (U.unop → R)
  map i := RingCat.ofHom
    { toFun := fun f x => f ⟨x.1, i.unop.le x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }

/-- The sheaf of rings `U ↦ (U → R)` on the point (global sections `R`). -/
def ringSheaf : Sheaf (Opens.grothendieckTopology pt) RingCat.{0} :=
  ⟨ringPre R, (Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget RingCat)).2
    (TopCat.Presheaf.toTypes_isSheaf pt (fun _ => R))⟩

/-- The ring of global sections `(⊤ → R)`. -/
abbrev RTop : Type := ↥(⊤ : Opens pt) → R

example : (ringSheaf R).obj.obj (op ⊤) = RingCat.of (RTop R) := rfl

/-- Global sections `M ↦ M(pt)`. -/
abbrev evalTop :
    SheafOfModules.{0} (ringSheaf R) ⥤ ModuleCat.{0} ((ringSheaf R).obj.obj (op ⊤)) :=
  SheafOfModules.evaluation _ (op ⊤)

section Test

variable (N : Type) [AddCommGroup N] [Module ((ringSheaf R).obj.obj (op ⊤)) N]

/-- The abelian presheaf `U ↦ (U → N)`. -/
def testPre : (Opens pt)ᵒᵖ ⥤ AddCommGrpCat.{0} where
  obj U := AddCommGrpCat.of (U.unop → N)
  map i := AddCommGrpCat.ofHom
    { toFun := fun f x => f ⟨x.1, i.unop.le x.2⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }

variable {R} in
/-- `(U → R) → (U → (⊤ → R))`, pointwise constants. -/
def constRing (U : (Opens pt)ᵒᵖ) :
    (ringSheaf R).obj.obj U →+* (U.unop → (ringSheaf R).obj.obj (op ⊤)) where
  toFun r x := show RTop R from fun _ => (show U.unop → R from r) x
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

instance testModule (U : (Opens pt)ᵒᵖ) :
    Module ((ringSheaf R).obj.obj U) ((testPre N).obj U) :=
  Module.compHom (U.unop → N) (constRing U)

/-- The sheaf of modules `U ↦ (U → N)`. -/
def testSheaf : SheafOfModules.{0} (ringSheaf R) where
  val := PresheafOfModules.ofPresheaf (testPre N) fun _ _ _ _ _ => rfl
  isSheaf := (Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget AddCommGrpCat)).2
    (TopCat.Presheaf.toTypes_isSheaf pt (fun _ => N))

variable {R N}

/-- Restriction of a section to the point. -/
def resTop (B : SheafOfModules.{0} (ringSheaf R)) {U : Opens pt} {x : pt} (h : x ∈ U) :
    B.val.obj (op U) →ₛₗ[((ringSheaf R).obj.map (homOfLE (top_le_of_mem h)).op).hom]
      (evalTop R).obj B :=
  B.val.restrictₛₗ _

theorem resTop_map (B : SheafOfModules.{0} (ringSheaf R)) {U V : Opens pt} (i : V ⟶ U) {x : pt}
    (h : x ∈ V) (b : B.val.obj (op U)) :
    resTop B h (B.val.map i.op b) = resTop B (i.le h) b := by
  exact (PresheafOfModules.map_comp_apply B.val i.op (homOfLE (top_le_of_mem h)).op b).symm

theorem resTop_top (B : SheafOfModules.{0} (ringSheaf R)) (b : B.val.obj (op ⊤)) :
    resTop B mem_top b = b := by
  change B.val.map (𝟙 (op (⊤ : Opens pt))) b = b
  simp
  rfl

theorem constRing_eq {U : Opens pt} (x : U) (r : (ringSheaf R).obj.obj (op U)) :
    (ringSheaf R).obj.map (homOfLE (top_le_of_mem x.2)).op r = constRing (op U) r x := by
  funext y
  exact congrArg (show U → R from r) (Subtype.ext (Subsingleton.elim _ _))

/-- `b ↦ (x ↦ p(b|_pt))`, from `B` to the test sheaf. -/
def testHom (B : SheafOfModules.{0} (ringSheaf R))
    (p : ((evalTop R).obj B) →ₗ[(ringSheaf R).obj.obj (op ⊤)] N) : B ⟶ testSheaf R N :=
  ⟨PresheafOfModules.homMk
    { app := fun U => AddCommGrpCat.ofHom
        { toFun := fun b x => p (resTop B x.2 b)
          map_zero' := by funext x; simp only [map_zero]; rfl
          map_add' := fun a b => by funext x; simp only [map_add]; rfl }
      naturality := fun U V i => by
        ext b
        funext x
        exact congrArg p (resTop_map B i.unop x.2 b) }
    fun U r m => by
      funext x
      change p (resTop B x.2 (r • m)) = constRing U r x • p (resTop B x.2 m)
      rw [(resTop B x.2).map_smulₛₗ, constRing_eq x r]
      exact p.map_smul _ _⟩

theorem testHom_app (B : SheafOfModules.{0} (ringSheaf R))
    (p : ((evalTop R).obj B) →ₗ[(ringSheaf R).obj.obj (op ⊤)] N) (b : B.val.obj (op ⊤)) :
    (show ↥(⊤ : Opens pt) → N from ((testHom B p).val.app (op ⊤) b))
      ⟨PUnit.unit, mem_top⟩ =
      p b :=
  congrArg p (resTop_top B b)

end Test

section Exact

variable {R}

theorem resTop_app {A B : SheafOfModules.{0} (ringSheaf R)} (f : A ⟶ B) {U : Opens pt} {x : pt}
    (h : x ∈ U) (a : A.val.obj (op U)) :
    resTop B h (f.val.app (op U) a) = (evalTop R).map f (resTop A h a) :=
  (PresheafOfModules.naturality_apply f.val (homOfLE (top_le_of_mem h)).op a).symm

/-- On the point, an epimorphism of sheaves of modules is surjective on global sections. -/
theorem surjective_of_epi {A B : SheafOfModules.{0} (ringSheaf R)} (f : A ⟶ B) [Epi f] :
    Function.Surjective ((evalTop R).map f) := by
  let p := (LinearMap.range ((evalTop R).map f).hom).mkQ
  have h0 : f ≫ testHom B p = 0 := by
    apply (SheafOfModules.fullyFaithfulForget _).map_injective
    apply PresheafOfModules.hom_ext
    rintro ⟨U⟩
    ext a
    funext x
    exact (congrArg p (resTop_app f x.2 a)).trans
      ((Submodule.Quotient.mk_eq_zero _).2 (LinearMap.mem_range_self _ _))
  have hg : testHom B p = 0 := (cancel_epi f).1 (h0.trans comp_zero.symm)
  intro b
  have hb : p b = 0 := by
    rw [← testHom_app B p b, hg]
    rfl
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hb
  obtain ⟨a, ha⟩ := hb
  exact ⟨a, ha⟩

variable (R)

instance : (evalTop R).PreservesEpimorphisms where
  preserves f _ := (ModuleCat.epi_iff_surjective _).2 (surjective_of_epi f)

instance : (evalTop R).PreservesZeroMorphisms where
  map_zero _ _ := rfl

instance : (evalTop R).PreservesHomology :=
  Functor.preservesHomology_of_preservesEpis_and_kernels _

instance : PreservesFiniteColimits (evalTop R) :=
  have := fun {X Y : SheafOfModules.{0} (ringSheaf R)} (f : X ⟶ Y) ↦
    Functor.PreservesHomology.preservesCokernel (evalTop R) f
  Functor.preservesFiniteColimits_of_preservesCokernels _

end Exact

end Point

section Serre

variable (S : Type) [Ring S] [IsNoetherianRing S]

/-- The finitely generated `S`-modules. -/
def finiteMod : ObjectProperty (ModuleCat.{0} S) := fun M => Module.Finite S M

instance : (finiteMod S).IsSerreClass where
  exists_zero := ⟨ModuleCat.of S PUnit, ModuleCat.isZero_of_subsingleton _,
    inferInstanceAs (Module.Finite S PUnit)⟩
  prop_of_mono {X Y} f hf hY := by
    have : Module.Finite S Y := hY
    exact Module.Finite.of_injective f.hom ((ModuleCat.mono_iff_injective f).1 hf)
  prop_of_epi {X Y} f hf hX := by
    have : Module.Finite S X := hX
    exact Module.Finite.of_surjective f.hom ((ModuleCat.epi_iff_surjective f).1 hf)
  prop_X₂_of_shortExact {T} hT h₁ h₃ := by
    have : Module.Finite S T.X₁ := h₁
    have : Module.Finite S T.X₃ := h₃
    have := isNoetherian_of_range_eq_ker T.f.hom T.g.hom hT.exact.moduleCat_range_eq_ker
    exact Module.IsNoetherian.finite S T.X₂

end Serre

section Coherent

variable (R : Type) [Ring R]

instance [IsNoetherianRing R] : IsNoetherianRing ((ringSheaf R).obj.obj (op ⊤)) :=
  inferInstanceAs (IsNoetherianRing (RTop R))

/-- The `𝒜`-modules with finitely generated global sections. -/
def holFG : ObjectProperty (SheafOfModules.{0} (ringSheaf R)) :=
  (finiteMod ((ringSheaf R).obj.obj (op ⊤))).inverseImage (evalTop R)

instance [IsNoetherianRing R] : (holFG R).IsSerreClass := by
  unfold holFG
  infer_instance

variable {R}

theorem subsingleton_bot (Z : SheafOfModules.{0} (ringSheaf R)) {U : Opens pt}
    (h : PUnit.unit ∉ U) : Subsingleton (Z.val.obj (op U)) :=
  AddCommGrpCat.subsingleton_of_isZero
    (TopCat.Sheaf.isTerminalOfEqEmpty ((SheafOfModules.toSheaf _).obj Z)
      (eq_bot_iff.2 fun y hy => h (by rwa [Subsingleton.elim y PUnit.unit] at hy))).isZero

/-- On the point, a morphism surjective on global sections is an epimorphism. -/
theorem epi_of_surjective {A B : SheafOfModules.{0} (ringSheaf R)} (f : A ⟶ B)
    (hf : Function.Surjective ((evalTop R).map f)) : Epi f := by
  refine Preadditive.epi_of_cancel_zero f fun {Z} g hg => ?_
  apply (SheafOfModules.fullyFaithfulForget _).map_injective
  apply PresheafOfModules.hom_ext
  rintro ⟨U⟩
  ext b
  by_cases h : PUnit.unit ∈ U
  · obtain rfl : U = ⊤ := le_antisymm le_top (top_le_of_mem h)
    obtain ⟨a, rfl⟩ := hf b
    exact congrArg (fun φ : A ⟶ Z => φ.val.app (op ⊤) a) hg
  · exact @Subsingleton.elim _ (subsingleton_bot Z h) _ _

/-- A global section of `M`, as an element of `M.sections`. -/
def secOf (M : SheafOfModules.{0} (ringSheaf R)) (m : M.val.obj (op ⊤)) : M.sections :=
  PresheafOfModules.sectionsMk (fun U => M.val.map (homOfLE (le_top : U.unop ≤ ⊤)).op m)
    fun _ _ i => (PresheafOfModules.map_comp_apply M.val _ i m).symm

theorem secOf_top (M : SheafOfModules.{0} (ringSheaf R)) (m : M.val.obj (op ⊤)) :
    (secOf M m).val (op ⊤) = m :=
  resTop_top M m

/-- Finitely many global sections generate a module with finitely generated global sections. -/
theorem exists_fin_epi [IsNoetherianRing R] (M : SheafOfModules.{0} (ringSheaf R))
    (hM : holFG R M) :
    ∃ (n : ℕ) (t : Fin n → M.sections), Epi (M.freeHomEquiv.symm t) := by
  have : Module.Finite ((ringSheaf R).obj.obj (op ⊤)) ((evalTop R).obj M) := hM
  obtain ⟨n, s, hs⟩ :=
    Module.Finite.exists_fin (R := (ringSheaf R).obj.obj (op ⊤)) (M := (evalTop R).obj M)
  let t : Fin n → M.sections := fun i => secOf M (s i)
  refine ⟨n, t, epi_of_surjective _ ?_⟩
  apply LinearMap.range_eq_top.1
  rw [eq_top_iff, ← hs, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  refine ⟨(SheafOfModules.freeSection (R := ringSheaf R) i).val (op ⊤), ?_⟩
  exact (congrArg (fun u : M.sections => u.val (op ⊤))
    (SheafOfModules.sectionsMap_freeHomEquiv_symm_freeSection t i)).trans (secOf_top M (s i))

variable (R) in
theorem holFG_unit : holFG R (SheafOfModules.unit (ringSheaf R)) :=
  Module.Finite.self ((ringSheaf R).obj.obj (op ⊤))

variable (R) in
theorem holFG_free [IsNoetherianRing R] (n : ℕ) :
    holFG R (SheafOfModules.free (R := ringSheaf R) (Fin n)) := by
  let e := PreservesCoproduct.iso (evalTop R)
      (fun _ : Fin n => SheafOfModules.unit (ringSheaf R)) ≪≫
    (biproduct.isoCoproduct _).symm ≪≫ ModuleCat.biproductIsoPi _
  have : Module.Finite ((ringSheaf R).obj.obj (op ⊤))
      (Fin n → (evalTop R).obj (SheafOfModules.unit (ringSheaf R))) :=
    have : Module.Finite ((ringSheaf R).obj.obj (op ⊤))
        ((evalTop R).obj (SheafOfModules.unit (ringSheaf R))) := holFG_unit R
    inferInstance
  exact (finiteMod _).prop_of_iso e.symm this

/-- Over a noetherian ring, a module with finitely generated global sections is coherent
(finitely presented). -/
theorem isFinitePresentation_of_holFG [IsNoetherianRing R] (M : SheafOfModules.{0} (ringSheaf R))
    (hM : holFG R M) :
    M.IsFinitePresentation := by
  obtain ⟨n, t, ht⟩ := exists_fin_epi M hM
  have hK : holFG R (kernel (M.freeHomEquiv.symm t)) :=
    (holFG R).prop_of_mono (kernel.ι _) (holFG_free R n)
  obtain ⟨m, t', ht'⟩ := exists_fin_epi _ hK
  let P : M.Presentation :=
    { generators := ⟨Fin n, t, ht⟩
      relations := ⟨Fin m, t', ht'⟩ }
  constructor
  refine ⟨P.quasicoherentData.shrink, ?_⟩
  constructor
  intro i
  exact ⟨⟨inferInstanceAs (Finite (Fin n))⟩, ⟨inferInstanceAs (Finite (Fin m))⟩⟩

end Coherent

namespace Weyl

open Polynomial

section

variable (k : Type) [Field k]

/-- Multiplication by `f` on `k[x]`. -/
def mulOp (f : k[X]) : Module.End k k[X] := LinearMap.mulLeft k f

/-- `∂ = d/dx` on `k[x]`. -/
def dOp : Module.End k k[X] := derivative

variable {k}

theorem mulOp_add (a b : k[X]) : mulOp k (a + b) = mulOp k a + mulOp k b :=
  LinearMap.ext fun g => by simp [mulOp, add_mul]

theorem mulOp_zero : mulOp k 0 = 0 := LinearMap.ext fun g => by simp [mulOp]

theorem mulOp_mul (a b : k[X]) : mulOp k (a * b) = mulOp k a * mulOp k b :=
  LinearMap.ext fun g => by simp [mulOp]

theorem mulOp_apply (a g : k[X]) : mulOp k a g = a * g := rfl

theorem dOp_apply (g : k[X]) : dOp k g = derivative g := rfl

theorem dOp_mulOp (a : k[X]) :
    dOp k * mulOp k a = mulOp k a * dOp k + mulOp k (derivative a) :=
  LinearMap.ext fun g => by
    simp only [Module.End.mul_apply, LinearMap.add_apply, mulOp_apply, dOp_apply, derivative_mul]
    ring

variable (k)

/-- `Σ aᵢ(x) ∂ⁱ ↦` the operator `Σ aᵢ ∂ⁱ` on `k[x]`. -/
def phi (p : k[X][X]) : Module.End k k[X] := p.sum fun i a => mulOp k a * dOp k ^ i

variable {k}

theorem phi_add (p q : k[X][X]) : phi k (p + q) = phi k p + phi k q :=
  sum_add_index _ _ _ (fun i => by simp [mulOp_zero]) fun i a b => by simp [mulOp_add, add_mul]

theorem phi_monomial (i : ℕ) (a : k[X]) : phi k (monomial i a) = mulOp k a * dOp k ^ i :=
  sum_monomial_index _ _ (by simp [mulOp_zero])

/-- Coefficientwise derivative on `k[x][∂]`. -/
def delta (q : k[X][X]) : k[X][X] :=
  ∑ i ∈ q.support, monomial i (derivative (q.coeff i))

theorem coeff_delta (q : k[X][X]) (n : ℕ) : (delta q).coeff n = derivative (q.coeff n) := by
  simp only [delta, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · simp [notMem_support_iff.1 h]

theorem delta_add (p q : k[X][X]) : delta (p + q) = delta p + delta q := by
  ext1 n; simp [coeff_delta]

theorem delta_monomial (i : ℕ) (a : k[X]) : delta (monomial i a) = monomial i (derivative a) := by
  ext1 n; simp only [coeff_delta, coeff_monomial]; split_ifs <;> simp

theorem dOp_phi (q : k[X][X]) : dOp k * phi k q = phi k (X * q + delta q) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp only [phi_add, mul_add, hp, hq, delta_add, mul_add]; abel
  | monomial i a =>
    rw [phi_monomial, delta_monomial, X_mul_monomial, phi_add, phi_monomial, phi_monomial,
      ← mul_assoc, dOp_mulOp, add_mul, pow_succ', mul_assoc]

theorem mulOp_phi (f : k[X]) (q : k[X][X]) : mulOp k f * phi k q = phi k (C f * q) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp only [phi_add, mul_add, hp, hq]
  | monomial i a => rw [phi_monomial, C_mul_monomial, phi_monomial, ← mul_assoc, mulOp_mul]

theorem phi_one : phi k 1 = 1 := by
  rw [← monomial_zero_one, phi_monomial]; exact LinearMap.ext fun g => by simp [mulOp]

theorem phi_mul_mem (p q : k[X][X]) : ∃ r, phi k p * phi k q = phi k r := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ =>
    obtain ⟨r₁, e₁⟩ := h₁; obtain ⟨r₂, e₂⟩ := h₂
    exact ⟨r₁ + r₂, by rw [phi_add, add_mul, e₁, e₂, phi_add]⟩
  | monomial i a =>
    have : ∀ i : ℕ, ∃ r, dOp k ^ i * phi k q = phi k r := by
      intro i
      induction i with
      | zero => exact ⟨q, by simp⟩
      | succ i ih =>
        obtain ⟨r, e⟩ := ih
        exact ⟨X * r + delta r, by rw [pow_succ', mul_assoc, e, dOp_phi]⟩
    obtain ⟨r, e⟩ := this i
    exact ⟨C a * r, by rw [phi_monomial, mul_assoc, e, mulOp_phi]⟩

variable (k)

/-- The Weyl algebra `A₁(k) = D(𝔸¹)`: the operators `Σ aᵢ(x) ∂ⁱ` on `k[x]`. -/
def weyl : Subalgebra k (Module.End k k[X]) where
  carrier := Set.range (phi k)
  mul_mem' := by
    rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
    obtain ⟨r, e⟩ := phi_mul_mem p q
    exact ⟨r, e.symm⟩
  add_mem' := by
    rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
    exact ⟨p + q, phi_add p q⟩
  algebraMap_mem' c := ⟨C (C c), by
    rw [← monomial_zero_left, phi_monomial]
    exact LinearMap.ext fun g => by
      simp [mulOp, Polynomial.smul_eq_C_mul, Module.algebraMap_end_apply]⟩

variable {k}

/-- `Σ aᵢ ∂ⁱ` as an element of `A₁`. -/
def toA (p : k[X][X]) : weyl k := ⟨phi k p, p, rfl⟩

theorem toA_add (p q : k[X][X]) : toA (p + q) = toA p + toA q := Subtype.ext (phi_add p q)

theorem toA_sub (p q : k[X][X]) : toA (p - q) = toA p - toA q :=
  Subtype.ext (by
    change phi k (p - q) = phi k p - phi k q
    rw [eq_sub_iff_add_eq, ← phi_add, sub_add_cancel])

theorem toA_surjective : Function.Surjective (toA (k := k)) := by
  rintro ⟨_, p, rfl⟩; exact ⟨p, rfl⟩

theorem toA_C_mul (f : k[X]) (q : k[X][X]) : toA (C f * q) = toA (C f) * toA q := by
  apply Subtype.ext
  change phi k (C f * q) = phi k (C f) * phi k q
  rw [← mulOp_phi, ← monomial_zero_left, phi_monomial, pow_zero, mul_one]

theorem toA_X_mul (q : k[X][X]) : toA (X * q + delta q) = toA X * toA q := by
  apply Subtype.ext
  change phi k (X * q + delta q) = phi k X * phi k q
  rw [← dOp_phi, ← monomial_one_one_eq_X, phi_monomial, pow_one]
  congr 1
  exact LinearMap.ext fun g => by simp [mulOp]

/-- `p` has `∂`-order at most `n`. -/
def Bdd (p : k[X][X]) (n : ℕ) : Prop := ∀ m, n < m → p.coeff m = 0

theorem bdd_natDegree (p : k[X][X]) : Bdd p p.natDegree :=
  fun _ h => coeff_eq_zero_of_natDegree_lt h

/-- The leading coefficients in order `n` of the left ideal `I`. -/
def lead (I : Submodule (weyl k) (weyl k)) (n : ℕ) : Ideal k[X] where
  carrier := {c | ∃ p, toA p ∈ I ∧ Bdd p n ∧ p.coeff n = c}
  zero_mem' := ⟨0, by
    have : toA (0 : k[X][X]) = 0 := Subtype.ext (by simp [toA, phi]); rw [this]; exact I.zero_mem,
    fun _ _ => by simp, by simp⟩
  add_mem' := by
    rintro _ _ ⟨p, hp, bp, rfl⟩ ⟨q, hq, bq, rfl⟩
    refine ⟨p + q, by rw [toA_add]; exact I.add_mem hp hq, fun m hm => ?_, by simp⟩
    simp [bp m hm, bq m hm]
  smul_mem' := by
    rintro f _ ⟨p, hp, bp, rfl⟩
    refine ⟨C f * p, by rw [toA_C_mul]; exact I.smul_mem _ hp, fun m hm => ?_, by simp⟩
    simp [bp m hm]

theorem lead_mono_n (I : Submodule (weyl k) (weyl k)) (n : ℕ) : lead I n ≤ lead I (n + 1) := by
  rintro _ ⟨p, hp, bp, rfl⟩
  refine ⟨X * p + delta p, by rw [toA_X_mul]; exact I.smul_mem _ hp, fun m hm => ?_, ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    simp [coeff_delta, bp m (by omega), bp (m + 1) (by omega)]
  · simp [coeff_delta, bp (n + 1) (by omega)]

theorem lead_le_of_le (I : Submodule (weyl k) (weyl k)) {n m : ℕ} (h : n ≤ m) :
    lead I n ≤ lead I m := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (lead_mono_n I _)

theorem lead_mono {I I' : Submodule (weyl k) (weyl k)} (h : I ≤ I') (n : ℕ) :
    lead I n ≤ lead I' n := by
  rintro _ ⟨p, hp, bp, rfl⟩; exact ⟨p, h hp, bp, rfl⟩

theorem le_of_lead_eq {I I' : Submodule (weyl k) (weyl k)} (h : I ≤ I')
    (he : ∀ n, lead I' n ≤ lead I n) : I' ≤ I := by
  suffices ∀ n p, Bdd p n → toA p ∈ I' → toA p ∈ I by
    intro a ha
    obtain ⟨p, rfl⟩ := toA_surjective a
    exact this _ p (bdd_natDegree p) ha
  intro n
  induction n with
  | zero =>
    intro p bp hp
    obtain ⟨q, hq, bq, e⟩ := he 0 ⟨p, hp, bp, rfl⟩
    have : p = q := by
      ext1 m
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · exact e.symm
      · rw [bp m hm, bq m hm]
    exact this ▸ hq
  | succ n ih =>
    intro p bp hp
    obtain ⟨q, hq, bq, e⟩ := he (n + 1) ⟨p, hp, bp, rfl⟩
    have : toA (p - q) ∈ I := ih _ (fun m hm => by
        rcases Nat.lt_or_ge (n + 1) m with h' | h'
        · simp [bp m h', bq m h']
        · obtain rfl : m = n + 1 := by omega
          simp [e]) (by
          rw [show p - q = p + C (-1) * q by rw [C_neg, C_1]; ring, toA_add, toA_C_mul]
          exact I'.add_mem hp (I'.smul_mem _ (h hq)))
    have := I.add_mem this hq
    rwa [← toA_add, sub_add_cancel] at this

/-- The ideal of `k[x][ξ]` of symbols-by-order of `I`. -/
def symb (I : Submodule (weyl k) (weyl k)) : Ideal k[X][X] where
  carrier := {p | ∀ n, p.coeff n ∈ lead I n}
  zero_mem' n := by simp
  add_mem' hp hq n := by simpa using (lead I n).add_mem (hp n) (hq n)
  smul_mem' r p hp n := by
    rw [smul_eq_mul, coeff_mul]
    exact Submodule.sum_mem _ fun x hx => Ideal.mul_mem_left _ _
      (lead_le_of_le I (by have := Finset.mem_antidiagonal.1 hx; omega) (hp x.2))

theorem monomial_mem_symb (I : Submodule (weyl k) (weyl k)) (n : ℕ) (c : k[X]) :
    monomial n c ∈ symb I ↔ c ∈ lead I n := by
  refine ⟨fun h => by simpa using h n, fun h m => ?_⟩
  rw [coeff_monomial]
  split_ifs with hm
  · exact hm ▸ h
  · exact (lead I m).zero_mem

theorem symb_strictMono : StrictMono (symb (k := k)) := by
  intro I I' h
  refine lt_of_le_of_ne (fun p hp n => lead_mono h.le n (hp n)) fun e => h.not_ge ?_
  refine le_of_lead_eq h.le fun n c hc => ?_
  rw [← monomial_mem_symb, e, monomial_mem_symb]
  exact hc

/-- `A₁(k)` is left noetherian: `symb` embeds its left ideals, strictly monotonically, into the
ideals of the noetherian ring `k[x][ξ]`. -/
instance isNoetherianRing_weyl : IsNoetherianRing (weyl k) := by
  refine isNoetherian_iff'.2 ⟨?_⟩
  have : WellFoundedGT (Ideal k[X][X]) := isNoetherian_iff'.1 inferInstance
  exact Subrelation.wf (fun {a b} h => symb_strictMono h) (InvImage.wf symb this.wf)

variable (k) in
/-- `∂ ∈ A₁`. -/
abbrev dA : weyl k := toA X

theorem dA_val : (dA k : Module.End k k[X]) = dOp k := by
  change phi k X = dOp k
  rw [← monomial_one_one_eq_X, phi_monomial, pow_one]
  exact LinearMap.ext fun g => by simp [mulOp]

theorem dA_pow_apply (n : ℕ) (g : k[X]) :
    ((dA k ^ n : weyl k) : Module.End k k[X]) g = derivative^[n] g := by
  rw [Subalgebra.coe_pow, dA_val, Module.End.pow_apply]
  rfl

theorem toA_C_apply (f g : k[X]) : ((toA (C f) : weyl k) : Module.End k k[X]) g = f * g := by
  change phi k (C f) g = f * g
  rw [← monomial_zero_left, phi_monomial, pow_zero, mul_one]
  rfl

variable [CharZero k]

/-- `A₁` is not artinian: `A₁ ⊋ A₁∂ ⊋ A₁∂² ⊋ ⋯` (`∂ⁿ xⁿ = n! ≠ 0` while `A₁∂ⁿ⁺¹` kills `xⁿ`). -/
theorem not_isArtinian : ¬ IsArtinian (weyl k) (weyl k) := by
  intro h
  let f : ℕ →o (Submodule (weyl k) (weyl k))ᵒᵈ :=
    ⟨fun n => OrderDual.toDual (Submodule.span (weyl k) {dA k ^ n}), by
      refine monotone_nat_of_le_succ fun n => ?_
      change Submodule.span _ {dA k ^ (n + 1)} ≤ Submodule.span _ {dA k ^ n}
      rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
      exact ⟨dA k, by rw [smul_eq_mul, ← pow_succ']⟩⟩
  obtain ⟨n, hn⟩ := IsArtinian.monotone_stabilizes f
  have e : Submodule.span (weyl k) {dA k ^ n} =
      Submodule.span (weyl k) {dA k ^ (n + 1)} :=
    congrArg OrderDual.ofDual (hn (n + 1) (Nat.le_succ n))
  have hm : dA k ^ n ∈ Submodule.span (weyl k) {dA k ^ (n + 1)} :=
    e ▸ Submodule.mem_span_singleton_self _
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hm
  have h1 := congrArg (fun b : weyl k => (b : Module.End k k[X]) (X ^ n)) ha
  simp only [smul_eq_mul, Subalgebra.coe_mul, Module.End.mul_apply, dA_pow_apply] at h1
  rw [iterate_derivative_eq_zero (by simp), map_zero, iterate_derivative_X_pow_eq_smul,
    Nat.sub_self, pow_zero] at h1
  have := congrArg (fun g => g.coeff 0) h1
  simp only [coeff_zero, coeff_smul, coeff_one_zero, Nat.descFactorial_self, smul_eq_mul,
    mul_one] at this
  exact (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)) this.symm

/-- `k[x]` is a simple `A₁`-module: `∂^{deg g} g` is a nonzero constant. -/
instance isSimpleModule_poly : IsSimpleModule (weyl k) k[X] := by
  refine isSimpleModule_iff_toSpanSingleton_surjective.2 ⟨inferInstance, fun g hg f => ?_⟩
  set n := g.natDegree
  set c := (derivative^[n] g).coeff 0
  have hconst : derivative^[n] g = C c := by
    apply eq_C_of_natDegree_eq_zero
    have := natDegree_iterate_derivative g n
    omega
  have hc : c ≠ 0 := by
    simp only [c, coeff_iterate_derivative, zero_add, Nat.descFactorial_self, nsmul_eq_mul]
    exact mul_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n))
      (leadingCoeff_ne_zero.2 hg)
  refine ⟨toA (C (f * C c⁻¹)) * dA k ^ n, ?_⟩
  change (((toA (C (f * C c⁻¹)) : weyl k) : Module.End k k[X]) *
    ((dA k ^ n : weyl k) : Module.End k k[X])) g = f
  rw [Module.End.mul_apply, dA_pow_apply, hconst, toA_C_apply, mul_assoc, ← C_mul,
    inv_mul_cancel₀ hc, C_1, mul_one]

open scoped IsSimpleOrder in
theorem isFiniteLength_poly : IsFiniteLength (weyl k) k[X] := by
  have := isSimpleModule_poly (k := k)
  have : IsSimpleOrder (Submodule (weyl k) k[X]) := this.toIsSimpleOrder
  exact isFiniteLength_iff_isNoetherian_isArtinian.2
    ⟨isNoetherian_iff'.2 inferInstance, ⟨wellFounded_lt⟩⟩

theorem not_isFiniteLength_weyl : ¬ IsFiniteLength (weyl k) (weyl k) := fun h =>
  not_isArtinian (isFiniteLength_iff_isNoetherian_isArtinian.1 h).2

end

end Weyl

section FiniteLength

variable (S : Type) [Ring S]

/-- The `S`-modules of finite length. -/
def finLen : ObjectProperty (ModuleCat.{0} S) := fun M => IsFiniteLength S M

instance : (finLen S).IsSerreClass where
  exists_zero := ⟨ModuleCat.of S PUnit, ModuleCat.isZero_of_subsingleton _,
    IsFiniteLength.of_subsingleton⟩
  prop_of_mono {X Y} f hf hY := by
    obtain ⟨_, _⟩ :=
      isFiniteLength_iff_isNoetherian_isArtinian.1 (show IsFiniteLength S Y from hY)
    have hi := (ModuleCat.mono_iff_injective f).1 hf
    exact isFiniteLength_iff_isNoetherian_isArtinian.2
      ⟨isNoetherian_of_injective f.hom hi, isArtinian_of_injective f.hom hi⟩
  prop_of_epi {X Y} f hf hX := by
    obtain ⟨_, _⟩ :=
      isFiniteLength_iff_isNoetherian_isArtinian.1 (show IsFiniteLength S X from hX)
    have hs := (ModuleCat.epi_iff_surjective f).1 hf
    exact isFiniteLength_iff_isNoetherian_isArtinian.2
      ⟨isNoetherian_of_surjective f.hom (LinearMap.range_eq_top.2 hs),
        isArtinian_of_surjective _ f.hom hs⟩
  prop_X₂_of_shortExact {T} hT h₁ h₃ := by
    obtain ⟨_, _⟩ :=
      isFiniteLength_iff_isNoetherian_isArtinian.1 (show IsFiniteLength S T.X₁ from h₁)
    obtain ⟨_, _⟩ :=
      isFiniteLength_iff_isNoetherian_isArtinian.1 (show IsFiniteLength S T.X₃ from h₃)
    have e := hT.exact.moduleCat_range_eq_ker
    exact isFiniteLength_iff_isNoetherian_isArtinian.2
      ⟨isNoetherian_of_range_eq_ker T.f.hom T.g.hom e,
        isArtinian_of_range_eq_ker T.f.hom T.g.hom e⟩

end FiniteLength

section Restrict

variable (R : Type) [Ring R]

/-- `R ≃ (⊤ → R)`, the constant global sections. -/
def constEquiv : R ≃+* (ringSheaf R).obj.obj (op ⊤) :=
  (RingEquiv.piUnique fun _ : ↥(⊤ : Opens pt) => R).symm

/-- Global sections, as an `R`-module. -/
abbrev evalR : SheafOfModules.{0} (ringSheaf R) ⥤ ModuleCat.{0} R :=
  evalTop R ⋙ ModuleCat.restrictScalars (constEquiv R).toRingHom

/-- The `𝒜`-modules whose global sections have finite length over `R`. -/
def holFL : ObjectProperty (SheafOfModules.{0} (ringSheaf R)) :=
  (finLen R).inverseImage (evalR R)

instance : PreservesFiniteLimits (evalR R) := by
  have : PreservesFiniteLimits (ModuleCat.restrictScalars (constEquiv R).toRingHom) :=
    inferInstance
  exact comp_preservesFiniteLimits _ _

instance : PreservesFiniteColimits (evalR R) := by
  have : PreservesFiniteColimits (ModuleCat.restrictScalars (constEquiv R).toRingHom) :=
    inferInstance
  exact comp_preservesFiniteColimits _ _

instance : (holFL R).IsSerreClass := by
  unfold holFL
  infer_instance

variable {R}

/-- Global sections of finite length are finitely generated. -/
theorem holFG_of_holFL (M : SheafOfModules.{0} (ringSheaf R)) (h : holFL R M) :
    holFG R M := by
  have h' : IsFiniteLength R ((evalR R).obj M) := h
  have : IsNoetherian R ((evalR R).obj M) :=
    (isFiniteLength_iff_isNoetherian_isArtinian.1 h').1
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := (evalR R).obj M)
  refine ⟨⟨s, eq_top_iff.2 fun x _ => ?_⟩⟩
  suffices ∀ y : (evalR R).obj M, y ∈ Submodule.span R (s : Set ((evalR R).obj M)) →
      (show (evalTop R).obj M from y) ∈
        Submodule.span _ (show Set ((evalTop R).obj M) from (s : Set ((evalR R).obj M))) from
    this x (hs ▸ Submodule.mem_top)
  intro y hy
  induction hy using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact Submodule.zero_mem _
  | add y z _ _ hy hz => exact Submodule.add_mem _ hy hz
  | smul r y _ hy => exact Submodule.smul_mem _ (constEquiv R r) hy

end Restrict

section Model

open Polynomial

/-- `𝒟 = A₁(ℂ) = Γ(𝔸¹, 𝒟_{𝔸¹})`, as the sheaf of rings `U ↦ (U → A₁(ℂ))` on the point. -/
abbrev weylSheaf : Sheaf (Opens.grothendieckTopology pt) RingCat.{0} :=
  ringSheaf (Weyl.weyl ℂ)

/-- Holonomic `𝒟`-modules on the affine line. `𝔸¹` is `𝒟`-affine, so `M_qc(𝒟_{𝔸¹})` is the
category of modules over `A₁(ℂ) = ℂ⟨x, ∂⟩`, here the `𝒜`-modules for `weylSheaf`. A finitely
generated `A₁`-module is holonomic iff it has finite length (Bernstein's finiteness theorem;
conversely, a module of finite length is torsion, and torsion `A₁`-modules have `d(M) ≤ 1`),
so `hol` is taken to be the class of finite-length modules (`holFL`). This class is thick
(`finLen`), and consists of coherent modules because `A₁` is noetherian
(`Weyl.isNoetherianRing_weyl`).
It separates holonomic from coherent: `𝒟` itself is coherent and not holonomic
(`weylUnit_not_hol`), while `𝒪 = ℂ[x]` is a nonzero holonomic module (`polySheaf_hol`).
See more: Miličić, *Localization and representation theory of reductive Lie groups*, §6 (p. 65,
prose before Lemma 6.1); Bernstein, *Algebraic theory of D-modules*, §1.
Catalogue: rt-con-bounded-derived-category-d-b-hol-complexes-holonomic-cohomol. -/
def holonomicWeyl : SheafOfModules.HolonomicClass weylSheaf where
  hol := holFL (Weyl.weyl ℂ)
  containsZero := inferInstance
  isClosedUnderIsomorphisms := inferInstance
  isClosedUnderKernels := inferInstance
  isClosedUnderCokernels := inferInstance
  isClosedUnderExtensions := inferInstance
  le_coherent M h := isFinitePresentation_of_holFG M (holFG_of_holFL M h)

/-- `𝒟 = A₁(ℂ)` is not holonomic: `A₁` is not artinian. -/
theorem weylUnit_not_hol : ¬ holonomicWeyl.hol (SheafOfModules.unit weylSheaf) := by
  intro h
  have h' : IsFiniteLength (Weyl.weyl ℂ)
      ((evalR (Weyl.weyl ℂ)).obj (SheafOfModules.unit weylSheaf)) := h
  let e : (evalR (Weyl.weyl ℂ)).obj (SheafOfModules.unit weylSheaf) ≅
      ModuleCat.of (Weyl.weyl ℂ) (Weyl.weyl ℂ) :=
    ModuleCat.restrictScalarsIsoOfEquiv (constEquiv (Weyl.weyl ℂ))
  exact Weyl.not_isFiniteLength_weyl (e.toLinearEquiv.isFiniteLength h')

/-- `𝒟` is coherent (free of rank one). -/
theorem weylUnit_isFinitePresentation :
    (SheafOfModules.unit weylSheaf).IsFinitePresentation :=
  isFinitePresentation_of_holFG _ (holFG_unit _)

/-- `A₁(ℂ)` acts on global sections through the constants. -/
instance polyModule : Module (weylSheaf.obj.obj (op ⊤)) ℂ[X] :=
  Module.compHom ℂ[X] (constEquiv (Weyl.weyl ℂ)).symm.toRingHom

/-- `𝒪 = ℂ[x]`, with `x` acting by multiplication and `∂` by `d/dx`. -/
abbrev polySheaf : SheafOfModules.{0} weylSheaf := testSheaf (Weyl.weyl ℂ) ℂ[X]

/-- The global sections of `𝒪` are `ℂ[x]`, as an `A₁(ℂ)`-module. -/
def polyEquiv : (evalR (Weyl.weyl ℂ)).obj polySheaf ≃ₗ[Weyl.weyl ℂ] ℂ[X] where
  toFun f := (show ↥(⊤ : Opens pt) → ℂ[X] from f) default
  invFun g := show ↥(⊤ : Opens pt) → ℂ[X] from fun _ => g
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := funext fun x => by rw [Subsingleton.elim x default]
  right_inv _ := rfl

/-- `𝒪 = ℂ[x]` is holonomic (a simple `A₁`-module). -/
theorem polySheaf_hol : holonomicWeyl.hol polySheaf :=
  show IsFiniteLength _ _ from polyEquiv.symm.isFiniteLength Weyl.isFiniteLength_poly

/-- `𝒪 = ℂ[x]` is nonzero. -/
theorem not_isZero_polySheaf : ¬ IsZero polySheaf := by
  intro h
  have := ModuleCat.subsingleton_of_isZero ((evalR (Weyl.weyl ℂ)).map_isZero h)
  have : Subsingleton ℂ[X] := polyEquiv.symm.injective.subsingleton
  exact one_ne_zero (Subsingleton.elim (1 : ℂ[X]) 0)

end Model

namespace Weyl

open Polynomial

section Twist

variable {k : Type} [Field k]

/-- `Σ aᵢ(x) ∂ⁱ ↦ Σ aᵢ Dⁱ`, for an operator `D` in place of `∂`. -/
def phiG (D : Module.End k k[X]) (p : k[X][X]) : Module.End k k[X] :=
  p.sum fun i a => mulOp k a * D ^ i

variable (D : Module.End k k[X])

theorem phiG_dOp (p : k[X][X]) : phiG (dOp k) p = phi k p := rfl

theorem phiG_add (p q : k[X][X]) : phiG D (p + q) = phiG D p + phiG D q :=
  sum_add_index _ _ _ (fun i => by simp [mulOp_zero]) fun i a b => by simp [mulOp_add, add_mul]

theorem phiG_monomial (i : ℕ) (a : k[X]) : phiG D (monomial i a) = mulOp k a * D ^ i :=
  sum_monomial_index _ _ (by simp [mulOp_zero])

theorem phiG_zero : phiG D 0 = 0 := sum_zero_index _

theorem phiG_one : phiG D 1 = 1 := by
  rw [← monomial_zero_one, phiG_monomial]; exact LinearMap.ext fun g => by simp [mulOp]

/-- `D` satisfies the Leibniz rule `D a = a D + a'`. -/
def Leibniz : Prop := ∀ a : k[X], D * mulOp k a = mulOp k a * D + mulOp k (derivative a)

theorem leibniz_dOp : Leibniz (dOp k) := dOp_mulOp

theorem leibniz_dOp_add_one : Leibniz (dOp k + 1) := fun a => by
  rw [add_mul, dOp_mulOp, one_mul, mul_add, mul_one]; abel

variable {D}

theorem D_phiG (hD : Leibniz D) (q : k[X][X]) : D * phiG D q = phiG D (X * q + delta q) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp only [phiG_add, mul_add, hp, hq, delta_add, mul_add]; abel
  | monomial i a =>
    rw [phiG_monomial, delta_monomial, X_mul_monomial, phiG_add, phiG_monomial, phiG_monomial,
      ← mul_assoc, hD, add_mul, pow_succ', mul_assoc]

theorem mulOp_phiG (f : k[X]) (q : k[X][X]) : mulOp k f * phiG D q = phiG D (C f * q) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp only [phiG_add, mul_add, hp, hq]
  | monomial i a => rw [phiG_monomial, C_mul_monomial, phiG_monomial, ← mul_assoc, mulOp_mul]

/-- `∂ⁱ q`, computed in normal form. -/
def dMul : ℕ → k[X][X] → k[X][X]
  | 0, q => q
  | i + 1, q => X * dMul i q + delta (dMul i q)

/-- The product in normal form. -/
def prodN (p q : k[X][X]) : k[X][X] := p.sum fun i a => C a * dMul i q

theorem D_pow_phiG (hD : Leibniz D) (i : ℕ) (q : k[X][X]) :
    D ^ i * phiG D q = phiG D (dMul i q) := by
  induction i with
  | zero => simp [dMul]
  | succ i ih => rw [pow_succ', mul_assoc, ih, D_phiG hD]; rfl

theorem phiG_mul (hD : Leibniz D) (p q : k[X][X]) :
    phiG D p * phiG D q = phiG D (prodN p q) := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ =>
    rw [phiG_add, add_mul, h₁, h₂, ← phiG_add, prodN, prodN, prodN,
      sum_add_index _ _ _ (fun i => by simp) fun i a b => by simp [add_mul]]
  | monomial i a =>
    rw [phiG_monomial, mul_assoc, D_pow_phiG hD, mulOp_phiG, prodN,
      sum_monomial_index _ _ (by simp)]

theorem mulOp_dOp_pow_apply (a g : k[X]) (i : ℕ) :
    (mulOp k a * dOp k ^ i) g = a * derivative^[i] g := by
  rw [Module.End.mul_apply, Module.End.pow_apply, mulOp_apply]; rfl

/-- The normal form `Σ aᵢ ∂ⁱ` of an element of `A₁`. -/
def pre (L : weyl k) : k[X][X] := L.2.choose

theorem phi_pre (L : weyl k) : phi k (pre L) = L := L.2.choose_spec

theorem dOp_add_one_pow_one (n : ℕ) : ((dOp k + 1) ^ n) (1 : k[X]) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih]
    change derivative (1 : k[X]) + 1 = 1
    rw [derivative_one, zero_add]

variable [CharZero k]

/-- `phi` is injective: `Σ aᵢ ∂ⁱ` applied to `x^m`, `m` the least index with `aₘ ≠ 0`, is
`m! aₘ ≠ 0`. -/
theorem phi_injective : Function.Injective (phi k) := by
  intro p q h
  rw [← sub_eq_zero]
  have h0 : phi k (p - q) = 0 := by
    have := phi_add (p - q) q
    rw [sub_add_cancel, h] at this
    exact add_eq_right.1 this.symm
  set r := p - q
  by_contra hr
  set m := r.natTrailingDegree
  have hm : r.coeff m ≠ 0 := mt trailingCoeff_eq_zero.1 hr
  have e : ∑ i ∈ r.support, (mulOp k (r.coeff i) * dOp k ^ i) (X ^ m) = 0 := by
    rw [← LinearMap.sum_apply]; exact congrArg (· (X ^ m)) h0
  rw [Finset.sum_eq_single m] at e
  · rw [mulOp_dOp_pow_apply, iterate_derivative_X_pow_eq_smul, Nat.sub_self, pow_zero,
      Nat.descFactorial_self, smul_eq_C_mul, mul_one] at e
    rcases mul_eq_zero.1 e with e | e
    · exact hm e
    · exact Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m) (C_eq_zero.1 e)
  · intro i hi him
    have : m < i := lt_of_le_of_ne (natTrailingDegree_le_of_mem_supp i hi) (Ne.symm him)
    rw [mulOp_dOp_pow_apply, iterate_derivative_eq_zero (by simpa using this), mul_zero]
  · intro h; exact absurd (mem_support_iff.2 hm) h

theorem pre_toA (p : k[X][X]) : pre (toA p) = p := phi_injective (phi_pre (toA p))

variable (k) in
/-- The twist `∂ ↦ ∂ + 1` (conjugation by `eˣ`): `Σ aᵢ ∂ⁱ ↦ Σ aᵢ (∂ + 1)ⁱ`, acting on `k[x]`. -/
def twist : weyl k →+* Module.End k k[X] where
  toFun L := phiG (dOp k + 1) (pre L)
  map_one' := by
    have : pre (1 : weyl k) = 1 := phi_injective ((phi_pre 1).trans phi_one.symm)
    rw [this, phiG_one]
  map_mul' L M := by
    have : pre (L * M) = prodN (pre L) (pre M) := phi_injective (by
      rw [phi_pre, ← phiG_dOp, ← phiG_mul leibniz_dOp, phiG_dOp, phiG_dOp, phi_pre, phi_pre]
      rfl)
    rw [this, phiG_mul leibniz_dOp_add_one]
  map_zero' := by
    have : pre (0 : weyl k) = 0 := phi_injective ((phi_pre 0).trans (phiG_zero _).symm)
    rw [this, phiG_zero]
  map_add' L M := by
    have : pre (L + M) = pre L + pre M := phi_injective (by
      rw [phi_add, phi_pre, phi_pre, phi_pre]
      rfl)
    rw [this, phiG_add]

theorem twist_toA_C (f : k[X]) : twist k (toA (C f)) = mulOp k f := by
  change phiG _ (pre (toA (C f))) = _
  rw [pre_toA, ← monomial_zero_left, phiG_monomial, pow_zero, mul_one]

theorem twist_dA : twist k (dA k) = dOp k + 1 := by
  change phiG _ (pre (toA X)) = _
  rw [pre_toA, ← monomial_one_one_eq_X, phiG_monomial, pow_one]
  have : mulOp k (1 : k[X]) = 1 := LinearMap.ext fun g => by simp [mulOp]
  rw [this, one_mul]

/-- `∂ - 1 ↦ d/dx`. -/
theorem twist_dA_sub_one : twist k (dA k - 1) = dOp k := by
  have h := (twist k).map_add (dA k - 1) 1
  have e : twist k (dA k - 1 + 1) = twist k (dA k) := congrArg (twist k)
    (Subtype.ext (sub_add_cancel (dA k : Module.End k k[X]) 1))
  rw [e, map_one, twist_dA] at h
  exact (add_right_cancel h).symm

variable (k) in
/-- `eˣ k[x]`: the `A₁`-module `k[x]` with `x` acting by multiplication and `∂` by `d/dx + 1`
(`∂(eˣ g) = eˣ (g' + g)`). -/
def ExpMod : Type := k[X]

instance : AddCommGroup (ExpMod k) := inferInstanceAs (AddCommGroup k[X])

instance : Nontrivial (ExpMod k) := inferInstanceAs (Nontrivial k[X])

/-- The action through `twist` (not through `A₁ ⊆ End k[x]`, which would give `k[x]` back). -/
instance : Module (weyl k) (ExpMod k) :=
  letI : Module (Module.End k k[X]) (ExpMod k) :=
    inferInstanceAs (Module (Module.End k k[X]) k[X])
  Module.compHom _ (twist k)

/-- A polynomial `g`, as the element `eˣ g`. -/
def ofPoly (g : k[X]) : ExpMod k := g

/-- `eˣ g ↦ g`. -/
def toPoly (g : ExpMod k) : k[X] := g

/-- The element `eˣ` of `eˣ k[x]`. -/
def expOne : ExpMod k := ofPoly 1

theorem exp_smul (L : weyl k) (g : ExpMod k) : L • g = ofPoly (twist k L (toPoly g)) := rfl

/-- `∂ⁿ eˣ = eˣ`. -/
theorem dA_pow_smul_expOne (n : ℕ) : (dA k ^ n) • expOne (k := k) = expOne := by
  rw [exp_smul, map_pow, twist_dA]
  exact congrArg ofPoly (dOp_add_one_pow_one n)

/-- `eˣ k[x]` is a simple `A₁`-module: `(∂ - 1)^{deg g} g` is a nonzero constant. -/
instance isSimpleModule_exp : IsSimpleModule (weyl k) (ExpMod k) := by
  refine isSimpleModule_iff_toSpanSingleton_surjective.2 ⟨inferInstance, fun g hg f => ?_⟩
  let g' : k[X] := toPoly g
  have hg' : g' ≠ 0 := hg
  set n := g'.natDegree
  set c := (derivative^[n] g').coeff 0
  have hconst : derivative^[n] g' = C c := by
    apply eq_C_of_natDegree_eq_zero
    have := natDegree_iterate_derivative g' n
    omega
  have hc : c ≠ 0 := by
    simp only [c, coeff_iterate_derivative, zero_add, Nat.descFactorial_self, nsmul_eq_mul]
    exact mul_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n))
      (leadingCoeff_ne_zero.2 hg')
  refine ⟨toA (C (toPoly f * C c⁻¹)) * (dA k - 1) ^ n, ?_⟩
  rw [LinearMap.toSpanSingleton_apply, exp_smul]
  change (twist k (toA (C (toPoly f * C c⁻¹)) * (dA k - 1) ^ n)) g' = toPoly f
  rw [map_mul, map_pow, twist_dA_sub_one, twist_toA_C,
    mulOp_dOp_pow_apply, hconst, mul_assoc, ← C_mul, inv_mul_cancel₀ hc, C_1, mul_one]

open scoped IsSimpleOrder in
theorem isFiniteLength_exp : IsFiniteLength (weyl k) (ExpMod k) := by
  have := isSimpleModule_exp (k := k)
  have : IsSimpleOrder (Submodule (weyl k) (ExpMod k)) := this.toIsSimpleOrder
  exact isFiniteLength_iff_isNoetherian_isArtinian.2
    ⟨isNoetherian_iff'.2 inferInstance, ⟨wellFounded_lt⟩⟩

end Twist

end Weyl

section LocNil

variable (S : Type) [Ring S] (d : S)

/-- The `S`-modules on which `d` acts locally nilpotently. -/
def locNil : ObjectProperty (ModuleCat.{0} S) := fun M => ∀ m : M, ∃ n : ℕ, d ^ n • m = 0

instance : (locNil S d).IsSerreClass where
  exists_zero := ⟨ModuleCat.of S PUnit, ModuleCat.isZero_of_subsingleton _,
    fun _ => ⟨0, Subsingleton.elim _ _⟩⟩
  prop_of_mono {X Y} f hf hY m := by
    obtain ⟨n, hn⟩ := hY (f m)
    refine ⟨n, (ModuleCat.mono_iff_injective f).1 hf ?_⟩
    rw [map_smul, hn, map_zero]
  prop_of_epi {X Y} f hf hX y := by
    obtain ⟨x, rfl⟩ := (ModuleCat.epi_iff_surjective f).1 hf y
    obtain ⟨n, hn⟩ := hX x
    exact ⟨n, by rw [← map_smul, hn, map_zero]⟩
  prop_X₂_of_shortExact {T} hT h₁ h₃ m := by
    obtain ⟨n, hn⟩ := h₃ (T.g m)
    have hm : d ^ n • m ∈ LinearMap.ker T.g.hom := by
      rw [LinearMap.mem_ker, map_smul]
      exact hn
    rw [← hT.exact.moduleCat_range_eq_ker] at hm
    obtain ⟨a, ha⟩ := hm
    obtain ⟨j, hj⟩ := h₁ a
    refine ⟨j + n, ?_⟩
    rw [pow_add, mul_smul, ← ha, ← map_smul, hj, map_zero]

end LocNil

section Inf

variable {C : Type*} [Category C] [Abelian C]

open ZeroObject in
/-- The intersection of two Serre classes is a Serre class. -/
theorem isSerreClass_inf (P Q : ObjectProperty C) [P.IsSerreClass] [Q.IsSerreClass] :
    (P ⊓ Q).IsSerreClass where
  exists_zero := ⟨0, isZero_zero C, P.prop_of_isZero (isZero_zero C),
    Q.prop_of_isZero (isZero_zero C)⟩
  prop_of_mono f _ h := ⟨P.prop_of_mono f h.1, Q.prop_of_mono f h.2⟩
  prop_of_epi f _ h := ⟨P.prop_of_epi f h.1, Q.prop_of_epi f h.2⟩
  prop_X₂_of_shortExact hT h₁ h₃ :=
    ⟨P.prop_X₂_of_shortExact hT h₁.1 h₃.1, Q.prop_X₂_of_shortExact hT h₁.2 h₃.2⟩

end Inf

section Regular

open Polynomial

/-- The `A₁(ℂ)`-modules (sheaves on the point) on whose global sections `∂` acts locally
nilpotently. -/
def dNil : ObjectProperty (SheafOfModules.{0} weylSheaf) :=
  (locNil (Weyl.weyl ℂ) (Weyl.dA ℂ)).inverseImage (evalR (Weyl.weyl ℂ))

instance : dNil.IsSerreClass := by
  unfold dNil
  infer_instance

/-- Regular holonomic `𝒟`-modules on the affine line `𝔸¹` (`𝒟 = A₁(ℂ)`, realised on the point as
in `holonomicWeyl`). The holonomic class is the finite-length class of `holonomicWeyl`; the
regular class is the holonomic modules on which `∂` acts locally nilpotently. These are the
`𝒪ⁿ = ℂ[x]ⁿ`, the regular holonomic modules that are `𝒪`-coherent (integrable connections on `𝔸¹`
with regular singularity at `∞`, hence trivial since `𝔸¹` is simply connected). The class is thick
(`locNil` is a Serre class), lies in `hol` by definition, contains the nonzero module `𝒪`
(`polySheaf_reg`), and misses `𝒟` itself. Under Riemann–Hilbert `D^b_rh(𝒟_{𝔸¹}) ≃ D^b_c(𝔸¹)` it
is the class of constant local systems of finite rank. It is a thick subclass of Kashiwara's class
of regular holonomic modules, not all of it: `δ₀ = A₁/A₁x` is regular holonomic with `∂` not
locally nilpotent.
See more: Kashiwara, *The Riemann–Hilbert problem for holonomic systems*, §6.2, unnumbered
(p. 354).
Catalogue: rt-con-derived-category-regular-holonomic-d-modules. -/
def regWeyl : ObjectProperty (SheafOfModules.{0} weylSheaf) := holFL (Weyl.weyl ℂ) ⊓ dNil

instance : regWeyl.IsSerreClass := isSerreClass_inf _ _

/-- The regular class lies in the holonomic class. -/
theorem regWeyl_le_hol : regWeyl ≤ holonomicWeyl.hol := fun _ h => h.1

/-- Regular holonomic `𝒟`-modules on the affine line `𝔸¹` (`𝒟 = A₁(ℂ)`, realised on the point as
in `holonomicWeyl`). The holonomic class is the finite-length class of `holonomicWeyl`; the
regular class is the holonomic modules on which `∂` acts locally nilpotently. These are the
`𝒪ⁿ = ℂ[x]ⁿ`, the regular holonomic modules that are `𝒪`-coherent (integrable connections on `𝔸¹`
with regular singularity at `∞`, hence trivial since `𝔸¹` is simply connected). The class is thick
(`locNil` is a Serre class), lies in `hol` by definition, contains the nonzero module `𝒪`
(`polySheaf_reg`), and misses `𝒟` itself. Under Riemann–Hilbert `D^b_rh(𝒟_{𝔸¹}) ≃ D^b_c(𝔸¹)` it
is the class of constant local systems of finite rank. It is a thick subclass of Kashiwara's class
of regular holonomic modules, not all of it: `δ₀ = A₁/A₁x` is regular holonomic with `∂` not
locally nilpotent.
See more: Kashiwara, *The Riemann–Hilbert problem for holonomic systems*, §6.2, unnumbered
(p. 354).
Catalogue: rt-con-derived-category-regular-holonomic-d-modules. -/
def regularHolonomicWeyl : SheafOfModules.HolonomicClass weylSheaf where
  hol := regWeyl
  containsZero := inferInstance
  isClosedUnderIsomorphisms := inferInstance
  isClosedUnderKernels := inferInstance
  isClosedUnderCokernels := inferInstance
  isClosedUnderExtensions := inferInstance
  le_coherent M h := isFinitePresentation_of_holFG M (holFG_of_holFL M h.1)

/-- `∂` acts locally nilpotently on `𝒪 = ℂ[x]`: `∂^{n+1}` kills polynomials of degree `n`. -/
theorem polySheaf_dNil : dNil polySheaf := by
  intro m
  refine ⟨(polyEquiv m).natDegree + 1, polyEquiv.injective ?_⟩
  rw [map_smul, map_zero]
  change ((Weyl.dA ℂ ^ _ : Weyl.weyl ℂ) : Module.End ℂ ℂ[X]) (polyEquiv m) = 0
  rw [Weyl.dA_pow_apply]
  exact iterate_derivative_eq_zero (Nat.lt_succ_self _)

/-- `𝒪 = ℂ[x]` is regular holonomic. -/
theorem polySheaf_reg : regWeyl polySheaf := ⟨polySheaf_hol, polySheaf_dNil⟩

/-- `𝒟 = A₁(ℂ)` is not regular holonomic (it is not holonomic). -/
theorem weylUnit_not_reg : ¬ regWeyl (SheafOfModules.unit weylSheaf) :=
  fun h => weylUnit_not_hol h.1

/-- `A₁(ℂ)` acts on global sections through the constants. -/
instance expModule : Module (weylSheaf.obj.obj (op ⊤)) (Weyl.ExpMod ℂ) :=
  Module.compHom (Weyl.ExpMod ℂ) (constEquiv (Weyl.weyl ℂ)).symm.toRingHom

/-- `𝒪 eˣ`, the `𝒟`-module of `eˣ` (`∂ - 1` acting by `d/dx`): holonomic, irregular at `∞`. -/
abbrev expSheaf : SheafOfModules.{0} weylSheaf := testSheaf (Weyl.weyl ℂ) (Weyl.ExpMod ℂ)

/-- The global sections of `𝒪 eˣ` are `eˣ ℂ[x]`, as an `A₁(ℂ)`-module. -/
def expEquiv : (evalR (Weyl.weyl ℂ)).obj expSheaf ≃ₗ[Weyl.weyl ℂ] Weyl.ExpMod ℂ where
  toFun f := (show ↥(⊤ : Opens pt) → Weyl.ExpMod ℂ from f) default
  invFun g := show ↥(⊤ : Opens pt) → Weyl.ExpMod ℂ from fun _ => g
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := funext fun x => by rw [Subsingleton.elim x default]
  right_inv _ := rfl

/-- `𝒪 eˣ` is holonomic (a simple `A₁`-module). -/
theorem expSheaf_hol : holonomicWeyl.hol expSheaf :=
  show IsFiniteLength _ _ from expEquiv.symm.isFiniteLength Weyl.isFiniteLength_exp

/-- `𝒪 eˣ` is not in the regular class: `∂ⁿ eˣ = eˣ ≠ 0`. -/
theorem expSheaf_not_reg : ¬ regWeyl expSheaf := by
  rintro ⟨-, h⟩
  obtain ⟨n, hn⟩ := h (expEquiv.symm Weyl.expOne)
  have := congrArg expEquiv hn
  rw [LinearEquiv.map_smul, map_zero, LinearEquiv.apply_symm_apply,
    Weyl.dA_pow_smul_expOne] at this
  exact one_ne_zero (α := ℂ[X]) this

/-- The model separates the classes: `𝒪` is regular holonomic and nonzero, `𝒪 eˣ` is holonomic
and not regular. -/
theorem reg_lt_hol : regWeyl < holonomicWeyl.hol :=
  lt_of_le_of_ne regWeyl_le_hol fun e =>
    expSheaf_not_reg (e ▸ expSheaf_hol)

end Regular

end RT.Witnesses.AlgebraicGeometry.DModule.Holonomic.DerivedCategory
