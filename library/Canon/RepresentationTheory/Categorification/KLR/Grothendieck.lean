import Canon.RepresentationTheory.Categorification.KLR.Module
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
import Mathlib.Data.Finsupp.Antidiagonal
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.TensorProduct.Basic

noncomputable section

open CategoryTheory CategoryTheory.Limits QuiverHecke TensorProduct

universe u v

abbrev Shuffle (m n : ℕ) : Type := {S : Finset (Fin (m + n)) // S.card = m}

namespace Shuffle

variable {α : Type*} {m n : ℕ}

def seq (σ : Shuffle m n) (i : Fin m → α) (j : Fin n → α) : Fin (m + n) → α := fun p =>
  if hp : p ∈ σ.1 then i ⟨(σ.1.filter (· < p)).card, by
    have := Finset.card_lt_card
      ((Finset.filter_ssubset (p := (· < p))).2 ⟨p, hp, lt_irrefl p⟩)
    have := σ.2; omega⟩
  else j ⟨(σ.1ᶜ.filter (· < p)).card, by
    have := Finset.card_lt_card
      ((Finset.filter_ssubset (p := (· < p))).2 ⟨p, Finset.mem_compl.2 hp, lt_irrefl p⟩)
    rw [Finset.card_compl, σ.2, Fintype.card_fin] at this; omega⟩

def left (σ : Shuffle m n) (k : Fin (m + n) → α) : Fin m → α := fun a =>
  k (((List.finRange (m + n)).filter (· ∈ σ.1)).getD a ⟨0, by have := a.pos; omega⟩)

@[inherit_doc left]
def right (σ : Shuffle m n) (k : Fin (m + n) → α) : Fin n → α := fun b =>
  k (((List.finRange (m + n)).filter (· ∉ σ.1)).getD b ⟨0, by have := b.pos; omega⟩)

end Shuffle

namespace QuiverHecke

variable {I : Type*} {m m' n : ℕ}

def Gen.labels : Gen I m → Fin m → I
  | .idem i | .dot _ i | .cross _ i => i

def Gen.sideLeft (h : m + m' = n) (j : Fin m' → I) : Gen I m → Gen I n
  | .idem i => .idem (Fin.append i j ∘ Fin.cast h.symm)
  | .dot a i => .dot (Fin.cast h (Fin.castAdd m' a)) (Fin.append i j ∘ Fin.cast h.symm)
  | .cross c i => .cross ⟨c, by have := c.isLt; omega⟩ (Fin.append i j ∘ Fin.cast h.symm)

def Gen.sideRight (h : m + m' = n) (i : Fin m → I) : Gen I m' → Gen I n
  | .idem j => .idem (Fin.append i j ∘ Fin.cast h.symm)
  | .dot b j => .dot (Fin.cast h (Fin.natAdd m b)) (Fin.append i j ∘ Fin.cast h.symm)
  | .cross c j => .cross ⟨m + c, by have := c.isLt; omega⟩ (Fin.append i j ∘ Fin.cast h.symm)

end QuiverHecke

namespace NonUnitalRingHom

variable {A B : Type u} [Ring A] [Ring B] (ι : B →ₙ+* A)

def cornerSubgroup (N : Type*) [AddCommGroup N] [Module A N] : AddSubgroup N where
  carrier := {x | ι 1 • x = x}
  add_mem' {x y} (hx : ι 1 • x = x) (hy : ι 1 • y = y) :=
    show ι 1 • (x + y) = x + y by rw [smul_add, hx, hy]
  zero_mem' := smul_zero _
  neg_mem' {x} (hx : ι 1 • x = x) := show ι 1 • -x = -x by rw [smul_neg, hx]

@[instance_reducible]
def cornerSubgroupModule (N : Type*) [AddCommGroup N] [Module A N] :
    Module B (ι.cornerSubgroup N) where
  smul b x := ⟨ι b • x.1, show ι 1 • ι b • x.1 = ι b • x.1 by rw [← mul_smul, ← map_mul, one_mul]⟩
  one_smul x := Subtype.ext x.2
  mul_smul b c x := Subtype.ext (show ι (b * c) • x.1 = ι b • ι c • x.1 by rw [map_mul, mul_smul])
  smul_zero b := Subtype.ext (show ι b • (0 : N) = 0 from smul_zero _)
  smul_add b x y := Subtype.ext
    (show ι b • (x.1 + y.1) = ι b • x.1 + ι b • y.1 from smul_add _ _ _)
  add_smul b c x := Subtype.ext
    (show ι (b + c) • x.1 = ι b • x.1 + ι c • x.1 by rw [map_add, add_smul])
  zero_smul x := Subtype.ext (show ι 0 • x.1 = 0 by rw [map_zero, zero_smul])

def inducedRelations (M : Type*) [AddCommGroup M] [Module B M] : Submodule A (A ⊗[ℤ] M) :=
  Submodule.span A {x | ∃ (a : A) (b : B) (m : M), x = (a * ι b) ⊗ₜ m - a ⊗ₜ (b • m)}

end NonUnitalRingHom

namespace ModuleCat

variable {A B : Type u} [Ring A] [Ring B] (ι : B →ₙ+* A)

attribute [local instance] NonUnitalRingHom.cornerSubgroupModule

def nonUnitalRestrict : ModuleCat.{v} A ⥤ ModuleCat.{v} B where
  obj N := ModuleCat.of B (ι.cornerSubgroup N)
  map f := ModuleCat.ofHom
    { toFun := fun x => ⟨f.hom x.1, show ι 1 • f.hom x.1 = f.hom x.1 by
        rw [← map_smul]; exact congrArg f.hom x.2⟩
      map_add' := fun x y => Subtype.ext (map_add f.hom x.1 y.1)
      map_smul' := fun b x => Subtype.ext (map_smul f.hom (ι b) x.1) }
  map_id _ := rfl
  map_comp _ _ := rfl

def nonUnitalInduce : ModuleCat.{v} B ⥤ ModuleCat.{max u v} A where
  obj M := ModuleCat.of A ((A ⊗[ℤ] M) ⧸ ι.inducedRelations M)
  map f := ModuleCat.ofHom <| Submodule.mapQ _ _
    (AlgebraTensorModule.map LinearMap.id (f.hom.restrictScalars ℤ)) <| Submodule.span_le.2 <| by
      rintro _ ⟨a, b, m, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap]
      exact Submodule.subset_span ⟨a, b, f.hom m, by
        simp only [AlgebraTensorModule.map_tmul, LinearMap.id_apply, map_sub,
          LinearMap.restrictScalars_apply, map_smul]⟩
  map_id _ := ModuleCat.hom_ext <| Submodule.linearMap_qext _ <|
    AlgebraTensorModule.ext fun _ _ => by
      simp only [hom_id, LinearMap.restrictScalars_id, AlgebraTensorModule.map_id,
        Submodule.mapQ_id, ofHom_id, LinearMap.id_comp, Submodule.mkQ_apply]
  map_comp _ _ := ModuleCat.hom_ext <| Submodule.linearMap_qext _ <|
    AlgebraTensorModule.ext fun _ _ => rfl

end ModuleCat

namespace SimpleGraph

variable {I : Type*} (G : SimpleGraph I) [DecidableEq I] [DecidableRel G.Adj] {m n : ℕ}

def klrShuffleDegree (σ : Shuffle m n) (i : Fin m → I) (j : Fin n → I) : ℤ :=
  -∑ p : Fin (m + n), ∑ p' : Fin (m + n), if p < p' ∧ p ∉ σ.1 ∧ p' ∈ σ.1 then
    (if σ.seq i j p = σ.seq i j p' then 2 else if G.Adj (σ.seq i j p) (σ.seq i j p') then -1 else 0)
    else 0

def quantumShuffle {S : Type*} [CommRing S] (q : Sˣ) (f : (Fin m → I) → S) (g : (Fin n → I) → S)
    (k : Fin (m + n) → I) : S :=
  ∑ σ : Shuffle m n,
    ((q ^ G.klrShuffleDegree σ (σ.left k) (σ.right k) : Sˣ) : S) * f (σ.left k) * g (σ.right k)

section Grothendieck

variable {G} {k : Type*} [CommRing k]

def GradedKlrModule.exactRelations {ν : I →₀ ℕ} {C : Type*} (F : C → G.GradedKlrModule.{v} k ν) :
    AddSubgroup (FreeAbelianGroup C) :=
  AddSubgroup.closure {x | ∃ (A B D : C) (f : GradedKlrModule.Hom (F A) (F B))
    (g : GradedKlrModule.Hom (F B) (F D)), Function.Injective f.hom ∧ Function.Surjective g.hom ∧
      LinearMap.range f.hom = LinearMap.ker g.hom ∧
      x = FreeAbelianGroup.of B - FreeAbelianGroup.of A - FreeAbelianGroup.of D}

variable (G k) in
abbrev KlrK0 (ν : I →₀ ℕ) : Type _ := FreeAbelianGroup (G.KlrPMod.{v} k ν) ⧸
  GradedKlrModule.exactRelations fun P : G.KlrPMod.{v} k ν => P.obj.obj

variable (G k) in
@[inherit_doc KlrK0] abbrev KlrG0 (ν : I →₀ ℕ) : Type _ := FreeAbelianGroup (G.KlrFMod.{v} k ν) ⧸
  GradedKlrModule.exactRelations fun M : G.KlrFMod.{v} k ν => M.obj

variable (G k) in
abbrev KlrK0Sum : Type _ := DirectSum (I →₀ ℕ) fun ν => G.KlrK0.{v} k ν

variable (G k) in
@[inherit_doc KlrK0Sum] abbrev KlrG0Sum : Type _ := DirectSum (I →₀ ℕ) fun ν => G.KlrG0.{v} k ν

variable {ν : I →₀ ℕ}

variable (G k ν) in
def KlrPMod.shift (a : ℤ) (P : G.KlrPMod.{v} k ν) : G.KlrPMod.{v} k ν :=
  ⟨⟨P.obj.obj.shift a, P.obj.property⟩, by
    let sh : ℤ → G.KlrMod.{v} k ν → G.KlrMod.{v} k ν := fun b Y => ⟨Y.obj.shift b, Y.property⟩
    refine ⟨fun {E X} f e _ => ?_⟩
    let e' : sh (-a) E ⟶ sh (-a) X := ⟨⟨e.hom.hom, fun d x hx => e.hom.map_mem _ x hx⟩⟩
    have he : Epi e' := by
      refine ⟨fun {Y} g h hgh => ?_⟩
      let g' : X ⟶ sh a Y := ⟨⟨g.hom.hom, fun d x hx => by
        have := g.hom.map_mem (d - a) x (by show x ∈ X.obj.grading _; rwa [sub_neg_eq_add,
          sub_add_cancel])
        exact this⟩⟩
      let h' : X ⟶ sh a Y := ⟨⟨h.hom.hom, fun d x hx => by
        have := h.hom.map_mem (d - a) x (by show x ∈ X.obj.grading _; rwa [sub_neg_eq_add,
          sub_add_cancel])
        exact this⟩⟩
      have : g' = h' := (cancel_epi e).1 (InducedCategory.hom_ext (GradedKlrModule.Hom.ext
        (congrArg (fun φ => φ.hom.hom) hgh)))
      exact InducedCategory.hom_ext (GradedKlrModule.Hom.ext (congrArg (fun φ => φ.hom.hom) this))
    let f₀ : P.obj ⟶ sh (-a) X := ⟨⟨f.hom.hom, fun d x hx => f.hom.map_mem _ x (by
      show x ∈ P.obj.obj.grading _; rwa [sub_neg_eq_add, add_sub_cancel_right])⟩⟩
    obtain ⟨f', hf'⟩ := Projective.factors (self := P.property) f₀ e'
    refine ⟨⟨⟨f'.hom.hom, fun d x hx => by
      have : f'.hom.hom x ∈ E.obj.grading (d - a - -a) := f'.hom.map_mem (d - a) x hx
      rwa [show d - a - -a = d by ring] at this⟩⟩, ?_⟩
    exact InducedCategory.hom_ext (GradedKlrModule.Hom.ext (congrArg (fun φ => φ.hom.hom) hf'))⟩

variable (G k ν) in
def KlrFMod.shift (a : ℤ) (M : G.KlrFMod.{v} k ν) : G.KlrFMod.{v} k ν :=
  ⟨M.obj.shift a, M.property⟩

def GradedKlrModule.shiftAction {C : Type*} (F : C → G.GradedKlrModule.{v} k ν) (s : ℤ → C → C)
    (hs : ∀ a, exactRelations F ≤ (exactRelations F).comap (FreeAbelianGroup.map (s a)))
    (s_zero : ∀ X, s 0 X = X) (s_add : ∀ a b X, s a (s b X) = s (a + b) X) :
    Multiplicative ℤ →* AddMonoid.End (FreeAbelianGroup C ⧸ exactRelations F) where
  toFun a := QuotientAddGroup.map _ _ (FreeAbelianGroup.map (s a.toAdd)) (hs _)
  map_one' := QuotientAddGroup.addMonoidHom_ext _ <| FreeAbelianGroup.lift_ext _ _ fun X => by
    simp only [toAdd_one, AddMonoidHom.coe_comp, QuotientAddGroup.coe_mk', Function.comp_apply,
      QuotientAddGroup.map_mk, FreeAbelianGroup.map_of_apply, s_zero]
    rfl
  map_mul' a b := QuotientAddGroup.addMonoidHom_ext _ <| FreeAbelianGroup.lift_ext _ _ fun X => by
    simp only [toAdd_mul, AddMonoidHom.coe_comp, QuotientAddGroup.coe_mk', Function.comp_apply,
      QuotientAddGroup.map_mk, FreeAbelianGroup.map_of_apply]
    rw [← s_add]
    rfl

instance KlrK0.instModule : Module (LaurentPolynomial ℤ) (G.KlrK0.{v} k ν) :=
  Module.compHom _ (AddMonoidAlgebra.lift ℤ _ ℤ (GradedKlrModule.shiftAction
    (fun P : G.KlrPMod.{v} k ν => P.obj.obj) (KlrPMod.shift G k ν)
    (fun a => (AddSubgroup.closure_le _).2 fun x ⟨A, B, D, f, g, hf, hg, hfg, hx⟩ => by
      subst hx
      simp only [SetLike.mem_coe, AddSubgroup.mem_comap, map_sub, FreeAbelianGroup.map_of_apply]
      exact AddSubgroup.subset_closure ⟨KlrPMod.shift G k ν a A, KlrPMod.shift G k ν a B,
        KlrPMod.shift G k ν a D, ⟨f.hom, fun d => f.map_mem (d - a)⟩,
        ⟨g.hom, fun d => g.map_mem (d - a)⟩, hf, hg, hfg, rfl⟩)
    (fun P => by
      have h0 (M : G.GradedKlrModule.{v} k ν) : M.shift 0 = M := by
        cases M
        simp only [GradedKlrModule.shift, sub_zero]
      obtain ⟨⟨P, hP⟩, hP'⟩ := P
      simp only [KlrPMod.shift, h0])
    (fun a b P => by
      have hss (M : G.GradedKlrModule.{v} k ν) : (M.shift b).shift a = M.shift (a + b) := by
        cases M
        simp only [GradedKlrModule.shift]
        congr 1
        funext d
        congr 1
        ring
      obtain ⟨⟨P, hP⟩, hP'⟩ := P
      simp only [KlrPMod.shift, hss]))).toRingHom

instance KlrG0.instModule : Module (LaurentPolynomial ℤ) (G.KlrG0.{v} k ν) :=
  Module.compHom _ (AddMonoidAlgebra.lift ℤ _ ℤ (GradedKlrModule.shiftAction
    (fun M : G.KlrFMod.{v} k ν => M.obj) (KlrFMod.shift G k ν)
    (fun a => (AddSubgroup.closure_le _).2 fun x ⟨A, B, D, f, g, hf, hg, hfg, hx⟩ => by
      subst hx
      simp only [SetLike.mem_coe, AddSubgroup.mem_comap, map_sub, FreeAbelianGroup.map_of_apply]
      exact AddSubgroup.subset_closure ⟨KlrFMod.shift G k ν a A, KlrFMod.shift G k ν a B,
        KlrFMod.shift G k ν a D, ⟨f.hom, fun d => f.map_mem (d - a)⟩,
        ⟨g.hom, fun d => g.map_mem (d - a)⟩, hf, hg, hfg, rfl⟩)
    (fun M => by
      have h0 (N : G.GradedKlrModule.{v} k ν) : N.shift 0 = N := by
        cases N
        simp only [GradedKlrModule.shift, sub_zero]
      obtain ⟨M, hM⟩ := M
      simp only [KlrFMod.shift, h0])
    (fun a b M => by
      have hss (N : G.GradedKlrModule.{v} k ν) : (N.shift b).shift a = N.shift (a + b) := by
        cases N
        simp only [GradedKlrModule.shift]
        congr 1
        funext d
        congr 1
        ring
      obtain ⟨M, hM⟩ := M
      simp only [KlrFMod.shift, hss]))).toRingHom

def klrPairingSum {L : Type*} [AddCommGroup L] {N : (I →₀ ℕ) → Type*} [∀ ν, AddCommGroup (N ν)]
    (p : ∀ ν, G.KlrK0.{v} k ν →+ N ν →+ L) : G.KlrK0Sum.{v} k →+ DirectSum (I →₀ ℕ) N →+ L :=
  DirectSum.toAddMonoid fun ν =>
    (p ν).compl₂ (DirectSum.component ℤ (I →₀ ℕ) N ν).toAddMonoidHom

def GradedKlrModule.pairingLift {C C' : Type*} (F : C → G.GradedKlrModule.{v} k ν)
    (F' : C' → G.GradedKlrModule.{v} k ν) {L : Type*} [AddCommGroup L] (φ : C → C' → L)
    (h₁ : ∀ (M : C') (A B D : C) (f : GradedKlrModule.Hom (F A) (F B))
      (g : GradedKlrModule.Hom (F B) (F D)), Function.Injective f.hom →
        Function.Surjective g.hom → LinearMap.range f.hom = LinearMap.ker g.hom →
          φ B M = φ A M + φ D M)
    (h₂ : ∀ (P : C) (A B D : C') (f : GradedKlrModule.Hom (F' A) (F' B))
      (g : GradedKlrModule.Hom (F' B) (F' D)), Function.Injective f.hom →
        Function.Surjective g.hom → LinearMap.range f.hom = LinearMap.ker g.hom →
          φ P B = φ P A + φ P D) :
    (FreeAbelianGroup C ⧸ exactRelations F) →+ (FreeAbelianGroup C' ⧸ exactRelations F') →+ L :=
  QuotientAddGroup.lift _ (FreeAbelianGroup.lift fun P =>
    QuotientAddGroup.lift _ (FreeAbelianGroup.lift (φ P)) <|
      (AddSubgroup.closure_le _).2 fun x ⟨A, B, D, f, g, hf, hg, hfg, hx⟩ => by
        subst hx
        simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, FreeAbelianGroup.lift_apply_of,
          h₂ P A B D f g hf hg hfg]
        abel) <|
    (AddSubgroup.closure_le _).2 fun x ⟨A, B, D, f, g, hf, hg, hfg, hx⟩ => by
      subst hx
      refine AddMonoidHom.mem_ker.2 (QuotientAddGroup.addMonoidHom_ext _
        (FreeAbelianGroup.lift_ext _ _ fun M => ?_))
      simp only [map_sub, FreeAbelianGroup.lift_apply_of, AddMonoidHom.coe_comp,
        Function.comp_apply, QuotientAddGroup.coe_mk', AddMonoidHom.sub_apply,
        AddMonoidHom.zero_comp, AddMonoidHom.zero_apply]
      change FreeAbelianGroup.lift (φ B) (FreeAbelianGroup.of M) -
        FreeAbelianGroup.lift (φ A) (FreeAbelianGroup.of M) -
          FreeAbelianGroup.lift (φ D) (FreeAbelianGroup.of M) = 0
      rw [FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of,
        FreeAbelianGroup.lift_apply_of, h₁ M A B D f g hf hg hfg]
      abel

variable (G k) in
def IsKlrAntiinvolution (ν : I →₀ ℕ) (ψ : G.KlrHull k ν.degree →+* (G.KlrHull k ν.degree)ᵐᵒᵖ) :
    Prop :=
  (∀ (c : k) a, ψ (c • a) = c • ψ a) ∧
    (∀ i : Fin ν.degree → I,
      ψ (Hull.gen _ _ ∅ (.idem i)) = MulOpposite.op (Hull.gen _ _ ∅ (.idem i))) ∧
    (∀ a, (ψ (ψ a).unop).unop = a) ∧
    (∀ d a, a ∈ G.klrGradedPart k ν.degree d → (ψ a).unop ∈ G.klrGradedPart k ν.degree d) ∧
    (∀ a i, ψ (Hull.gen _ _ ∅ (.dot a i)) = MulOpposite.op (Hull.gen _ _ ∅ (.dot a i))) ∧
    ∀ c i, ψ (Hull.gen _ _ ∅ (.cross c i)) = MulOpposite.op (Hull.gen _ _ ∅ (.cross c (i ∘ sw c)))

variable (G k) in
abbrev KlrAntiinvolution (ν : I →₀ ℕ) : Type _ :=
  {ψ : G.KlrHull k ν.degree →+* (G.KlrHull k ν.degree)ᵐᵒᵖ // G.IsKlrAntiinvolution k ν ψ}

end Grothendieck

section Pairing

variable {G} {k : Type*} [Field k] {ν : I →₀ ℕ} (ψ : G.KlrAntiinvolution k ν)

def GradedKlrModule.pairingCoeff (P M : G.GradedKlrModule.{v} k ν) (d : ℤ) : ℤ :=
  Module.finrank k ((⨆ a : ℤ, Submodule.map₂ (TensorProduct.mk k P.carrier M.carrier)
    (P.grading a) (M.grading (d - a))).map (Submodule.span k {x | ∃ (a : G.KlrHull k ν.degree)
      (p : P.carrier) (m : M.carrier), x = (MulOpposite.unop (ψ.1 a) • p) ⊗ₜ m - p ⊗ₜ (a • m)}).mkQ)

open scoped Classical in
def GradedKlrModule.pairing (P M : G.GradedKlrModule.{v} k ν) : HahnSeries ℤ ℤ :=
  if h : BddBelow (Function.support (P.pairingCoeff ψ M)) then .ofSuppBddBelow _ h else 0

end Pairing

section Parabolic

variable {G} {k : Type*} [CommRing k] {ν : I →₀ ℕ}

variable (G k) in
structure KlrParabolicInclusion (ν ν' μ : I →₀ ℕ) (h : ν + ν' = μ) where
  toHom : G.KlrHull k ν.degree ⊗[k] G.KlrHull k ν'.degree →ₙ+* G.KlrHull k μ.degree
  map_smul (c : k) (x) : toHom (c • x) = c • toHom x
  map_unit_left (y) : toHom (1 ⊗ₜ y) = toHom (G.klrUnit k ν ⊗ₜ y)
  map_unit_right (x) : toHom (x ⊗ₜ 1) = toHom (x ⊗ₜ G.klrUnit k ν')
  map_sideLeft (g : Gen I ν.degree) (j : Fin ν'.degree → I) : g.labels ∈ KLR.seq _ ν →
    j ∈ KLR.seq _ ν' → toHom ((Hull.gen _ _ ∅ g : G.KlrHull k ν.degree) ⊗ₜ
      (Hull.gen _ _ ∅ (.idem j) : G.KlrHull k ν'.degree)) =
        Hull.gen _ _ ∅ (g.sideLeft (by rw [← h, map_add]) j)
  map_sideRight (i : Fin ν.degree → I) (g : Gen I ν'.degree) : i ∈ KLR.seq _ ν →
    g.labels ∈ KLR.seq _ ν' → toHom ((Hull.gen _ _ ∅ (.idem i) : G.KlrHull k ν.degree) ⊗ₜ
      (Hull.gen _ _ ∅ g : G.KlrHull k ν'.degree)) =
        Hull.gen _ _ ∅ (g.sideRight (by rw [← h, map_add]) i)

namespace KlrParabolicInclusion

variable {ν' ν'' ν''' μ : I →₀ ℕ} {h : ν + ν' = μ} (ι : G.KlrParabolicInclusion k ν ν' μ h)

def bimodule {h' : ν'' + ν''' = μ} (ι' : G.KlrParabolicInclusion k ν'' ν''' μ h') :
    Submodule k (G.KlrHull k μ.degree) :=
  LinearMap.range (LinearMap.mulLeft k (ι.toHom 1 * G.klrUnit k μ) ∘ₗ
    LinearMap.mulRight k (G.klrUnit k μ * ι'.toHom 1))

variable {h' : ν'' + ν''' = μ} (ι' : G.KlrParabolicInclusion k ν'' ν''' μ h')

instance bimodule.instModuleLeft :
    Module (G.KlrHull k ν.degree ⊗[k] G.KlrHull k ν'.degree) (ι.bimodule ι') where
  smul a x := ⟨ι.toHom a * x, by
    have : DecidableEq I := Classical.decEq I
    have hfin (α : I →₀ ℕ) : (KLR.seq α.degree α).Finite :=
      (Set.Finite.pi (t := fun _ : Fin α.degree => (α.support : Set I))
        fun _ => α.support.finite_toSet).subset fun i (hi : Finset.univ.val.map i = _) b _ => by
          have : i b ∈ Finset.univ.val.map i := Multiset.mem_map_of_mem _ (Finset.mem_univ_val b)
          rw [hi, Finsupp.mem_toMultiset] at this
          exact this
    have hsum (α : I →₀ ℕ) :
        G.klrUnit k α = ∑ i ∈ (hfin α).toFinset, Hull.gen _ _ ∅ (.idem i) :=
      finsum_mem_eq_finite_toFinset_sum _ _
    have hunit {j : Fin μ.degree → I} (hj : j ∈ KLR.seq _ μ) :
        G.klrUnit k μ * Hull.gen _ _ ∅ (.idem j) = Hull.gen _ _ ∅ (.idem j) := by
      have hii (i : Fin μ.degree → I) :
          (Hull.gen _ _ ∅ (.idem i) : G.KlrHull k μ.degree) * Hull.gen _ _ ∅ (.idem j) =
            if i = j then Hull.gen _ _ ∅ (.idem i) else 0 := by
        have := RingQuot.mkAlgHom_rel k (s := fun a b => Rel (G.klrQ.map
          (MvPolynomial.map (Int.castRingHom k))) a b ∨
            a ∈ (∅ : Set (FreeAlgebra k (Gen I μ.degree))) ∧ b = 0) (Or.inl (Rel.idem i j))
        simp only [Hull.gen, ← map_mul, this]
        split_ifs <;> simp only [map_zero]
      rw [hsum μ, Finset.sum_mul, Finset.sum_eq_single j (fun b _ hb => by rw [hii, if_neg hb])
        (fun h => absurd ((hfin μ).mem_toFinset.2 hj) h), hii, if_pos rfl]
    have hμ1 : G.klrUnit k μ * ι.toHom 1 = ι.toHom 1 := by
      have hd : ν.degree + ν'.degree = μ.degree := by rw [← h, map_add]
      rw [Algebra.TensorProduct.one_def, ι.map_unit_left, ι.map_unit_right, hsum ν, hsum ν',
        TensorProduct.sum_tmul, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [TensorProduct.tmul_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hi' : Finset.univ.val.map i = Finsupp.toMultiset ν := (hfin ν).mem_toFinset.1 hi
      have hj' : Finset.univ.val.map j = Finsupp.toMultiset ν' := (hfin ν').mem_toFinset.1 hj
      rw [ι.map_sideLeft (.idem i) j ((hfin ν).mem_toFinset.1 hi) ((hfin ν').mem_toFinset.1 hj)]
      refine hunit (j := Fin.append i j ∘ Fin.cast hd.symm) (show Finset.univ.val.map _ = _ from ?_)
      rw [Fin.univ_val_map] at hi' hj' ⊢
      rw [← show Finsupp.toMultiset (ν + ν') = Finsupp.toMultiset μ by rw [h], map_add, ← hi',
        ← hj', Multiset.coe_add, ← List.ofFn_fin_append]
      exact congrArg _ (List.ofFn_congr hd (Fin.append i j)).symm
    have h1a : ι.toHom 1 * ι.toHom a = ι.toHom a := by rw [← map_mul, one_mul]
    have ha1 : ι.toHom a * ι.toHom 1 = ι.toHom a := by rw [← map_mul, mul_one]
    have hμa : G.klrUnit k μ * ι.toHom a = ι.toHom a := by rw [← h1a, ← mul_assoc, hμ1]
    obtain ⟨y, hy⟩ := x.2
    refine ⟨ι.toHom a * G.klrUnit k μ * y, ?_⟩
    rw [← hy]
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, mul_assoc]
    rw [← mul_assoc (G.klrUnit k μ) (ι.toHom a), hμa, ← mul_assoc (ι.toHom 1) (ι.toHom a), h1a,
      ← mul_assoc (ι.toHom a) (ι.toHom 1), ha1]⟩
  one_smul x := Subtype.ext (show ι.toHom 1 * x.1 = x.1 by
    obtain ⟨y, hy⟩ := x.2
    rw [← hy]
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
      ← mul_assoc, ← map_mul, mul_one])
  mul_smul a b x := Subtype.ext (show ι.toHom (a * b) * x = ι.toHom a * (ι.toHom b * x) by
    rw [map_mul, mul_assoc])
  smul_zero a := Subtype.ext (mul_zero (ι.toHom a))
  smul_add a x y := Subtype.ext (mul_add (ι.toHom a) x y)
  add_smul a b x := Subtype.ext (show ι.toHom (a + b) * x = ι.toHom a * x + ι.toHom b * x by
    rw [map_add, add_mul])
  zero_smul x := Subtype.ext (show ι.toHom 0 * x = 0 by rw [map_zero, zero_mul])

instance bimodule.instModuleRight :
    Module (G.KlrHull k ν''.degree ⊗[k] G.KlrHull k ν'''.degree)ᵐᵒᵖ (ι.bimodule ι') where
  smul b x := ⟨x * ι'.toHom b.unop, by
    have : DecidableEq I := Classical.decEq I
    have hfin (α : I →₀ ℕ) : (KLR.seq α.degree α).Finite :=
      (Set.Finite.pi (t := fun _ : Fin α.degree => (α.support : Set I))
        fun _ => α.support.finite_toSet).subset fun i (hi : Finset.univ.val.map i = _) c _ => by
          have : i c ∈ Finset.univ.val.map i := Multiset.mem_map_of_mem _ (Finset.mem_univ_val c)
          rw [hi, Finsupp.mem_toMultiset] at this
          exact this
    have hsum (α : I →₀ ℕ) :
        G.klrUnit k α = ∑ i ∈ (hfin α).toFinset, Hull.gen _ _ ∅ (.idem i) :=
      finsum_mem_eq_finite_toFinset_sum _ _
    have hunit {j : Fin μ.degree → I} (hj : j ∈ KLR.seq _ μ) :
        Hull.gen _ _ ∅ (.idem j) * G.klrUnit k μ = Hull.gen _ _ ∅ (.idem j) := by
      have hii (i : Fin μ.degree → I) :
          (Hull.gen _ _ ∅ (.idem j) : G.KlrHull k μ.degree) * Hull.gen _ _ ∅ (.idem i) =
            if j = i then Hull.gen _ _ ∅ (.idem j) else 0 := by
        have := RingQuot.mkAlgHom_rel k (s := fun a b => Rel (G.klrQ.map
          (MvPolynomial.map (Int.castRingHom k))) a b ∨
            a ∈ (∅ : Set (FreeAlgebra k (Gen I μ.degree))) ∧ b = 0) (Or.inl (Rel.idem j i))
        simp only [Hull.gen, ← map_mul, this]
        split_ifs <;> simp only [map_zero]
      rw [hsum μ, Finset.mul_sum, Finset.sum_eq_single j
        (fun c _ hc => by rw [hii, if_neg (Ne.symm hc)])
        (fun h => absurd ((hfin μ).mem_toFinset.2 hj) h), hii, if_pos rfl]
    have hμ1 : ι'.toHom 1 * G.klrUnit k μ = ι'.toHom 1 := by
      have hd : ν''.degree + ν'''.degree = μ.degree := by rw [← h', map_add]
      rw [Algebra.TensorProduct.one_def, ι'.map_unit_left, ι'.map_unit_right, hsum ν'',
        hsum ν''', TensorProduct.sum_tmul, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [TensorProduct.tmul_sum, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hi' : Finset.univ.val.map i = Finsupp.toMultiset ν'' := (hfin ν'').mem_toFinset.1 hi
      have hj' : Finset.univ.val.map j = Finsupp.toMultiset ν''' := (hfin ν''').mem_toFinset.1 hj
      rw [ι'.map_sideLeft (.idem i) j ((hfin ν'').mem_toFinset.1 hi)
        ((hfin ν''').mem_toFinset.1 hj)]
      refine hunit (j := Fin.append i j ∘ Fin.cast hd.symm) (show Finset.univ.val.map _ = _ from ?_)
      rw [Fin.univ_val_map] at hi' hj' ⊢
      rw [← show Finsupp.toMultiset (ν'' + ν''') = Finsupp.toMultiset μ by rw [h'], map_add,
        ← hi', ← hj', Multiset.coe_add, ← List.ofFn_fin_append]
      exact congrArg _ (List.ofFn_congr hd (Fin.append i j)).symm
    have h1b : ι'.toHom 1 * ι'.toHom b.unop = ι'.toHom b.unop := by rw [← map_mul, one_mul]
    have hb1 : ι'.toHom b.unop * ι'.toHom 1 = ι'.toHom b.unop := by rw [← map_mul, mul_one]
    have hbμ : ι'.toHom b.unop * G.klrUnit k μ = ι'.toHom b.unop := by
      rw [← hb1, mul_assoc, hμ1]
    obtain ⟨y, hy⟩ := x.2
    refine ⟨y * G.klrUnit k μ * ι'.toHom b.unop, ?_⟩
    rw [← hy]
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, mul_assoc]
    rw [h1b, ← mul_assoc (ι'.toHom b.unop) (G.klrUnit k μ), hbμ, hb1]⟩
  one_smul x := Subtype.ext (show x.1 * ι'.toHom 1 = x.1 by
    obtain ⟨y, hy⟩ := x.2
    rw [← hy]
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
      mul_assoc, ← map_mul, mul_one])
  mul_smul b c x := Subtype.ext (show x.1 * ι'.toHom (b * c).unop =
      x.1 * ι'.toHom c.unop * ι'.toHom b.unop by
    rw [MulOpposite.unop_mul, map_mul, mul_assoc])
  smul_zero b := Subtype.ext (zero_mul (ι'.toHom b.unop))
  smul_add b x y := Subtype.ext (add_mul x.1 y.1 (ι'.toHom b.unop))
  add_smul b c x := Subtype.ext (show x.1 * ι'.toHom (b + c).unop =
      x.1 * ι'.toHom b.unop + x.1 * ι'.toHom c.unop by
    rw [MulOpposite.unop_add, map_add, mul_add])
  zero_smul x := Subtype.ext (show x.1 * ι'.toHom (0 : _ᵐᵒᵖ).unop = 0 by
    rw [MulOpposite.unop_zero, map_zero, mul_zero])

instance bimodule.instSMulCommClass :
    SMulCommClass (G.KlrHull k ν.degree ⊗[k] G.KlrHull k ν'.degree)
      (G.KlrHull k ν''.degree ⊗[k] G.KlrHull k ν'''.degree)ᵐᵒᵖ (ι.bimodule ι') :=
  ⟨fun a b x => Subtype.ext (show ι.toHom a * (x.1 * ι'.toHom b.unop) =
    ι.toHom a * x.1 * ι'.toHom b.unop from (mul_assoc _ _ _).symm)⟩

abbrev res := ModuleCat.nonUnitalRestrict.{_, v} (A := G.KlrHull k μ.degree)
  (B := G.KlrHull k ν.degree ⊗[k] G.KlrHull k ν'.degree)
  { toFun := ι.toHom
    map_mul' := map_mul ι.toHom
    map_zero' := map_zero ι.toHom
    map_add' := map_add ι.toHom }

@[inherit_doc res]
abbrev ind := ModuleCat.nonUnitalInduce.{_, v} (A := G.KlrHull k μ.degree)
  (B := G.KlrHull k ν.degree ⊗[k] G.KlrHull k ν'.degree)
  { toFun := ι.toHom
    map_mul' := map_mul ι.toHom
    map_zero' := map_zero ι.toHom
    map_add' := map_add ι.toHom }

end KlrParabolicInclusion

variable (G k) (ι : ∀ ν ν' μ h, G.KlrParabolicInclusion k ν ν' μ h)

def klrGlobalRes : (∀ μ : I →₀ ℕ, ModuleCat.{v} (G.KlrHull k μ.degree)) ⥤
    ∀ p : (I →₀ ℕ) × (I →₀ ℕ), ModuleCat.{v} (G.KlrHull k p.1.degree ⊗[k] G.KlrHull k p.2.degree) :=
  Functor.pi' fun p => Pi.eval _ (p.1 + p.2) ⋙ (ι p.1 p.2 _ rfl).res

def klrGlobalInd :
    (∀ p : (I →₀ ℕ) × (I →₀ ℕ),
      ModuleCat.{v} (G.KlrHull k p.1.degree ⊗[k] G.KlrHull k p.2.degree)) ⥤
      ∀ μ : I →₀ ℕ, ModuleCat (G.KlrHull k μ.degree) :=
  Functor.pi' fun μ => Functor.pi' (fun q : Finset.HasAntidiagonal.antidiagonal μ =>
    Pi.eval _ q.1 ⋙ (ι q.1.1 q.1.2 μ (Finset.HasAntidiagonal.mem_antidiagonal.1 q.2)).ind) ⋙
      (piEquivalenceFunctorDiscrete _ _).functor ⋙ colim

end Parabolic

end SimpleGraph
