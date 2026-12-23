import Canon.Other.Proofs.LinkHomology.BarNatan.SideBySide
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Quotient.Bilinear

/-!
# Cobordisms modulo local relations, and Bar-Natan's category of dotted cobordisms

A local picture is a surface in a ball that meets the sphere in some circles: a cobordism from
those circles to nothing. A combination of local pictures that is declared to vanish gives the
relation that it vanishes wherever it is glued into a cobordism with that many extra circles.
Composition is compatible with this, so the quotient of the linear category of cobordisms by any
local relations is again a linear category.

The case of §11.2 of Bar-Natan's paper on tangles and cobordisms is his category of dotted
cobordisms: a sphere is zero, a sphere with one dot is one, a sheet with two dots is zero, and a
neck may be cut into the two ways of putting one dot on the two discs left by the cut.
-/

namespace Canon.BarNatan

section Quotient

open Cobordism

variable (k : Type*) [CommRing k]

/-- A linear combination of local pictures on `m` circles, for some `m`. -/
abbrev LocalPicture : Type _ :=
  Σ m : ℕ, Cobordism (Smoothing.ofCircles (Fin m)) Smoothing.empty →₀ k

variable {k} {n : ℕ} {S T U V : Smoothing n}

/-- Composition of linear combinations of cobordisms, bilinearly. -/
noncomputable def compLinear :
    (Cobordism S T →₀ k) →ₗ[k] (Cobordism T U →₀ k) →ₗ[k] (Cobordism S U →₀ k) :=
  Finsupp.lsum k fun f => LinearMap.toSpanSingleton k _ (Finsupp.lmapDomain k k f.comp)

@[simp] lemma compLinear_single (f : Cobordism S T) (g : Cobordism T U) (a b : k) :
    compLinear (Finsupp.single f a) (Finsupp.single g b) = Finsupp.single (f.comp g) (a * b) := by
  simp [compLinear, Finsupp.mapDomain_single, Finsupp.smul_single]

lemma compLinear_single_left (f : Cobordism S T) (y : Cobordism T U →₀ k) :
    compLinear (Finsupp.single f 1) y = y.mapDomain f.comp := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add y y' h h' => simp [h, h', Finsupp.mapDomain_add]
  | single g b => simp [Finsupp.mapDomain_single]

lemma compLinear_single_right (x : Cobordism S T →₀ k) (g : Cobordism T U) :
    compLinear x (Finsupp.single g 1) = x.mapDomain fun f => f.comp g := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add y y' h h' => simp [h, h', Finsupp.mapDomain_add]
  | single f a => simp [Finsupp.mapDomain_single]

/-- The combination of cobordisms obtained by gluing a local picture into a cobordism with
further circles in its target. -/
noncomputable def glueLocal {m : ℕ} (X : Cobordism S (T.addCircles (Fin m)))
    (r : Cobordism (Smoothing.ofCircles (Fin m)) Smoothing.empty →₀ k) : Cobordism S T →₀ k :=
  r.mapDomain fun P => X.comp (sideBySide (Cobordism.id T) P)

/-- The combinations of cobordisms that the local relations `R` kill: the span of every gluing of
a member of `R` into a cobordism. -/
noncomputable def localSubmodule (R : Set (LocalPicture k)) (S T : Smoothing n) :
    Submodule k (Cobordism S T →₀ k) :=
  Submodule.span k {x | ∃ r ∈ R, ∃ X : Cobordism S (T.addCircles (Fin r.1)), x = glueLocal X r.2}

variable {R : Set (LocalPicture k)}

lemma glueLocal_mem {r : LocalPicture k} (hr : r ∈ R)
    (X : Cobordism S (T.addCircles (Fin r.1))) : glueLocal X r.2 ∈ localSubmodule R S T :=
  Submodule.subset_span ⟨r, hr, X, rfl⟩

lemma mapDomain_comp_mem (f : Cobordism S T) {y : Cobordism T U →₀ k}
    (hy : y ∈ localSubmodule R T U) : y.mapDomain f.comp ∈ localSubmodule R S U := by
  refine (Submodule.map_le_iff_le_comap.1 ?_ : localSubmodule R T U ≤
    (localSubmodule R S U).comap (Finsupp.lmapDomain k k f.comp)) hy
  rw [localSubmodule, Submodule.map_span_le]
  rintro _ ⟨r, hr, X, rfl⟩
  rw [Finsupp.lmapDomain_apply, glueLocal, ← Finsupp.mapDomain_comp]
  convert glueLocal_mem hr (f.comp X) using 1
  exact congr_arg (fun φ => r.2.mapDomain φ) (funext fun P => (Cobordism.assoc _ _ _).symm)

lemma mapDomain_comp_right_mem (g : Cobordism T U) {x : Cobordism S T →₀ k}
    (hx : x ∈ localSubmodule R S T) :
    x.mapDomain (fun f => f.comp g) ∈ localSubmodule R S U := by
  refine (Submodule.map_le_iff_le_comap.1 ?_ : localSubmodule R S T ≤
    (localSubmodule R S U).comap (Finsupp.lmapDomain k k fun f => f.comp g)) hx
  rw [localSubmodule, Submodule.map_span_le]
  rintro _ ⟨r, hr, X, rfl⟩
  rw [Finsupp.lmapDomain_apply, glueLocal, ← Finsupp.mapDomain_comp]
  convert glueLocal_mem hr (X.comp (g.addCircles (Fin r.1))) using 1
  refine congr_arg (fun φ => r.2.mapDomain φ) (funext fun P => ?_)
  simp only [Function.comp_apply]
  rw [Cobordism.assoc, sideBySide_id_comp, Cobordism.assoc, addCircles_comp_sideBySide]

lemma compLinear_mem_of_left {x : Cobordism S T →₀ k} (hx : x ∈ localSubmodule R S T)
    (y : Cobordism T U →₀ k) : compLinear x y ∈ localSubmodule R S U := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add y y' h h' => rw [map_add]; exact add_mem h h'
  | single g b =>
    rw [← Finsupp.smul_single_one, map_smul, compLinear_single_right]
    exact Submodule.smul_mem _ _ (mapDomain_comp_right_mem g hx)

lemma compLinear_mem_of_right (x : Cobordism S T →₀ k) {y : Cobordism T U →₀ k}
    (hy : y ∈ localSubmodule R T U) : compLinear x y ∈ localSubmodule R S U := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x x' h h' => rw [map_add, LinearMap.add_apply]; exact add_mem h h'
  | single f a =>
    rw [← Finsupp.smul_single_one, map_smul, LinearMap.smul_apply, compLinear_single_left]
    exact Submodule.smul_mem _ _ (mapDomain_comp_mem f hy)

variable (R) in
/-- The morphisms modulo local relations. -/
abbrev LocalHom (S T : Smoothing n) : Type _ :=
  (Cobordism S T →₀ k) ⧸ localSubmodule R S T

variable (R) in
/-- The class of a cobordism modulo local relations. -/
noncomputable def localClass (f : Cobordism S T) : LocalHom R S T :=
  Submodule.Quotient.mk (Finsupp.single f 1)

/-- Composition of classes modulo local relations. -/
noncomputable def localComp :
    LocalHom R S T →ₗ[k] LocalHom R T U →ₗ[k] LocalHom R S U :=
  LinearMap.liftQ₂ (localSubmodule R S T) (localSubmodule R T U)
    (compLinear.compr₂ (localSubmodule R S U).mkQ)
    (fun _ hx => LinearMap.mem_ker.2 <| LinearMap.ext fun y =>
      (Submodule.Quotient.mk_eq_zero _).2 (compLinear_mem_of_left hx y))
    (fun _ hy => LinearMap.mem_ker.2 <| LinearMap.ext fun x =>
      (Submodule.Quotient.mk_eq_zero _).2 (compLinear_mem_of_right x hy))

@[simp] lemma localComp_localClass (f : Cobordism S T) (g : Cobordism T U) :
    localComp (localClass R f) (localClass R g) = localClass R (f.comp g) := by
  simp [localComp, localClass]

/-- A linear map out of the morphisms is determined by its values on cobordisms. -/
lemma localHom_ext {M : Type*} [AddCommGroup M] [Module k M] {φ ψ : LocalHom R S T →ₗ[k] M}
    (h : ∀ f, φ (localClass R f) = ψ (localClass R f)) : φ = ψ := by
  apply Submodule.linearMap_qext
  ext f
  exact h f

lemma localComp_id (x : LocalHom R S T) : localComp x (localClass R (Cobordism.id T)) = x := by
  suffices (localComp (U := T)).flip (localClass R (Cobordism.id T)) = LinearMap.id from
    LinearMap.congr_fun this x
  exact localHom_ext fun f => by simp [Cobordism.comp_id]

lemma id_localComp (x : LocalHom R S T) : localComp (localClass R (Cobordism.id S)) x = x := by
  suffices localComp (localClass R (Cobordism.id S)) = LinearMap.id from
    LinearMap.congr_fun this x
  exact localHom_ext fun f => by simp [Cobordism.id_comp]

lemma localComp_assoc (x : LocalHom R S T) (y : LocalHom R T U) (z : LocalHom R U V) :
    localComp (localComp x y) z = localComp x (localComp y z) := by
  induction x using Submodule.Quotient.induction_on with | _ x => ?_
  induction y using Submodule.Quotient.induction_on with | _ y => ?_
  induction z using Submodule.Quotient.induction_on with | _ z => ?_
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x x' h h' => simp [h, h']
  | single f a =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y y' h h' => simp [h, h']
    | single g b =>
      induction z using Finsupp.induction_linear with
      | zero => simp
      | add z z' h h' => simp [h, h']
      | single h c => simp [localComp, Cobordism.assoc, mul_assoc]

open CategoryTheory

/-- The objects of the category of cobordisms between smoothings with `n` ends, which are also
those of its quotient by any local relations `R`: smoothings.



-/
structure LocalCob (R : Set (LocalPicture k)) (n : ℕ) where
  /-- The smoothing underlying an object. -/
  smoothing : Smoothing n

namespace LocalCob

/-- The category of dotted cobordisms modulo any set `R` of local relations: a morphism is a
linear combination of cobordisms, dots allowed, modulo the span of all combinations into which a
relation has been glued, and composition is stacking. Its instance at `dottedRelations` is
`DottedCob.category`; the part spanned by cobordisms without dots at `localRelations` is
`UndottedCob.category`. -/
noncomputable instance category (n : ℕ) : Category (LocalCob R n) where
  Hom X Y := LocalHom R X.smoothing Y.smoothing
  id X := localClass R (Cobordism.id X.smoothing)
  comp x y := localComp x y
  id_comp := id_localComp
  comp_id := localComp_id
  assoc := localComp_assoc

noncomputable instance (X Y : LocalCob R n) : AddCommGroup (X ⟶ Y) :=
  inferInstanceAs (AddCommGroup (LocalHom R X.smoothing Y.smoothing))

noncomputable instance (X Y : LocalCob R n) : Module k (X ⟶ Y) :=
  inferInstanceAs (Module k (LocalHom R X.smoothing Y.smoothing))

noncomputable instance (n : ℕ) : Preadditive (LocalCob R n) where
  add_comp := by
    intros
    simp only [CategoryStruct.comp]
    exact LinearMap.map_add₂ _ _ _ _
  comp_add := by
    intros
    simp only [CategoryStruct.comp]
    exact map_add _ _ _

noncomputable instance (n : ℕ) : Linear k (LocalCob R n) where
  smul_comp X Y Z c x y :=
    LinearMap.congr_fun (map_smul (localComp (R := R) (S := X.smoothing) (T := Y.smoothing)
      (U := Z.smoothing)) c x) y
  comp_smul X Y Z x c y :=
    map_smul (localComp (R := R) (S := X.smoothing) (T := Y.smoothing) (U := Z.smoothing) x) c y

/-- The morphism given by one cobordism. -/
noncomputable abbrev ofCobordism {X Y : LocalCob R n}
    (f : Cobordism X.smoothing Y.smoothing) : X ⟶ Y :=
  localClass R f

end LocalCob

end Quotient

open ComponentData Sum

variable {C : Type} [Fintype C] [DecidableEq C]

lemma ComponentData.isSurface_zero_iff {S T : Smoothing 0} (p : ComponentData (Atom S T)) :
    p.IsSurface ↔ ∃ g : ℕ, p.degree = 2 - 2 * (g : ℤ) - p.boundary.card := by
  have hw : walls p = ∅ := Subsingleton.elim _ _
  have hb : boundaryCircles p = p.boundary.card := by
    have h₁ := Finset.card_toLeft_add_card_toRight (u := p.boundary)
    have h₂ := Finset.card_toLeft_add_card_toRight (u := p.boundary.toRight)
    have h₃ : p.boundary.toRight.toRight.card = 0 := by
      rw [show p.boundary.toRight.toRight = walls p from rfl, hw, Finset.card_empty]
    rw [boundaryCircles, hw, Finset.image_empty, Finset.card_empty]
    omega
  rw [IsSurface, hw, hb]
  simp only [Finset.notMem_empty, false_implies, implies_true, true_and, Finset.card_empty,
    Nat.cast_zero, add_zero]
  exact exists_congr fun g => ⟨fun h => by omega, fun h => by omega⟩

namespace Cobordism

/-- A closed connected surface of genus `g` with `d` dots, as a cobordism from nothing to
nothing. -/
def closedSurface (g d : ℕ) : Cobordism (Smoothing.ofCircles (Fin 0)) Smoothing.empty where
  components := {⟨∅, 2 - 2 * g, d⟩}
  countP_eq_one a := by rcases a with x | x | x <;> exact x.elim0
  isSurface p hp := by
    rw [Multiset.mem_singleton] at hp
    subst hp
    exact (ComponentData.isSurface_zero_iff _).2 ⟨g, by simp⟩

/-- A disc on each of the circles, with `d c` dots on the disc at the circle `c`. -/
def caps (d : C → ℕ) : Cobordism (Smoothing.ofCircles C) Smoothing.empty where
  components := (Finset.univ : Finset C).val.map fun c => ⟨{inl c}, 1, d c⟩
  countP_eq_one a := by
    rcases a with c | x | x
    · rw [Multiset.countP_map, ← Finset.filter_val, ← Finset.card_def]
      simp [Finset.filter_eq]
    · exact x.elim0
    · exact x.elim0
  isSurface p hp := by
    rw [Multiset.mem_map] at hp
    obtain ⟨c, -, rfl⟩ := hp
    exact (ComponentData.isSurface_zero_iff _).2 ⟨0, by simp⟩

/-- An undotted tube joining the circles `i` and `j`, with an undotted disc on every other
circle. -/
def tube (i j : C) (h : i ≠ j) : Cobordism (Smoothing.ofCircles C) Smoothing.empty where
  components := ⟨{inl i, inl j}, 0, 0⟩ ::ₘ
    (({i, j} : Finset C)ᶜ).val.map fun c => ⟨{inl c}, 1, 0⟩
  countP_eq_one a := by
    rcases a with c | x | x
    · rw [Multiset.countP_cons, Multiset.countP_map, ← Finset.filter_val, ← Finset.card_def]
      by_cases hc : c = i ∨ c = j
      · rw [if_pos (by simpa using hc), Finset.filter_eq_empty_iff.2, Finset.card_empty]
        intro x hx
        simp only [Finset.mem_singleton, inl.injEq]
        rintro rfl
        simp at hx
        tauto
      · rw [if_neg (by simpa using hc)]
        simp only [not_or] at hc
        simp [Finset.filter_eq, hc.1, hc.2]
    · exact x.elim0
    · exact x.elim0
  isSurface p hp := by
    rw [Multiset.mem_cons, Multiset.mem_map] at hp
    rcases hp with rfl | ⟨c, -, rfl⟩
    · exact (ComponentData.isSurface_zero_iff _).2 ⟨0, by simp [h]⟩
    · exact (ComponentData.isSurface_zero_iff _).2 ⟨0, by simp⟩

end Cobordism

open Cobordism Finsupp

variable (k : Type*) [CommRing k]

/-- The local relations for dotted cobordisms: the sphere vanishes, the sphere with one dot is
one, a sheet with two dots vanishes, and a tube is the sum of the two ways of dotting one of the
two discs that replace it.



-/
noncomputable def dottedRelations : Set (LocalPicture k) :=
  {⟨0, single (closedSurface 0 0) 1⟩,
    ⟨0, single (closedSurface 0 1) 1 - single (Cobordism.id Smoothing.empty) 1⟩,
    ⟨1, single (caps fun _ => 2) 1⟩,
    ⟨2, single (tube 0 1 Fin.zero_ne_one) 1 - single (caps ![1, 0]) 1 -
      single (caps ![0, 1]) 1⟩}

/-- The objects of Bar-Natan's category `Cob³•/l` of dotted cobordisms between smoothings with
`n` ends modulo the local relations over `k`: smoothings. The category on them is
`DottedCob.category`.



-/
abbrev DottedCob (n : ℕ) : Type 1 :=
  LocalCob (dottedRelations k) n

variable {k}

/-- The category `Cob³•/l`: a morphism is a linear combination of dotted cobordisms modulo every
gluing of one of the four relations `dottedRelations`, the identity is the product cobordism and
composition is stacking.



-/
noncomputable instance DottedCob.category (n : ℕ) : CategoryTheory.Category (DottedCob k n) :=
  LocalCob.category _

variable {n : ℕ}

/-- The morphism of `DottedCob k n` given by a dotted cobordism.

-/
noncomputable abbrev DottedCob.ofCobordism {X Y : DottedCob k n}
    (f : Cobordism X.smoothing Y.smoothing) : X ⟶ Y :=
  localClass (dottedRelations k) f

end Canon.BarNatan
