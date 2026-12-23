import Canon.Lemmas.HigherCat.Equivariant
import Canon.Lemmas.StatementNotions.Supercohomology.BoundaryMaps
import Canon.Lemmas.StatementNotions.Supercohomology.PointGroup
import Canon.Lemmas.StatementNotions.Supercohomology.TwoCosets
import Canon.StatementNotions.SupercohomologySpace
import Mathlib.Analysis.Complex.Circle
import Canon.Algebra.Superalgebra.BrauerWall.Sanity
import Canon.Lemmas.TensorCat.VecG.InvertibleClasses
import Canon.Lemmas.TensorCat.WittGroup.CyclicKernel
import Canon.Lemmas.TensorCat.WittGroup.SuperKernel
import Canon.ModularExtension.MinimalClasses.Sanity
import Canon.TensorCat.SuperVec

/-!
# Tests for the superspace of supercohomology

* **Homotopy groups.** The superspace `Σ⁴SH` is simply connected, its homotopy groups in the
  dimensions two, three and four are `ℤ/2`, `ℤ/2` and `ℂˣ`, and the others are trivial.  They are
  those of the double delooping of the invertible module categories over `sVect`: the Brauer–Wall
  group of `ℂ`, the group of invertible objects of `sVect` and `ℂˣ`.
* **Fermion parity.** It acts freely, an orbit is a cocycle with its twist, and the twists are the
  cocycles of degree two, so that the homotopy quotient of `Σ⁴SH` is a space over `B²ℤ/2`.
* **k-invariants.** They are `Sq²`: on `Bℤ/2` the square of the generator is not a Majorana layer
  and the third power not a fermion layer, but both are for a twist given by the square, as
  `Sq² + t` vanishes on them.
* **Values.** All maps from `Bℤ/2` to `Σ⁴SH` are homotopic, and there are sixteen classes of maps of
  superspaces from the point, as many as minimal non-degenerate extensions of `sVect` and as many as
  elements of the kernel of the map from the Witt group to the super Witt group.
* **The law of the phases.** It is the one that Wang and Gu print, with Steenrod's products, and
  phases of absolute value one are enough.  Phases exist over all lower layers on a simplex; they
  would not if the exponents of the fourth roots of unity were not taken modulo two.
-/

namespace StatementNotions.SupercohomologySpaceSanity

open CategoryTheory Opposite HigherFusion Supercocycle Supersimplex Cochain

section Homotopy

open Simplicial SSet

/-- The space is a Kan complex. -/
theorem kanComplex : KanComplex supercohomologySpace.X := kanComplex_supercohomologySpace

/-- Any two vertices are joined by an edge. -/
theorem exists_edge (x y : supercohomologySpace.X _⦋0⦌) :
    ∃ e : supercohomologySpace.X _⦋1⦌, supercohomologySpace.X.δ 1 e = x ∧
      supercohomologySpace.X.δ 0 e = y :=
  exists_edge_supercohomologySpace x y

/-- The space is simply connected: a map on the boundary of a triangle extends to the triangle. -/
theorem exists_extension_circle (f : (∂Δ[2] : SSet.{0}) ⟶ supercohomologySpace.X) :
    ∃ τ : Δ[2] ⟶ supercohomologySpace.X, ∂Δ[2].ι ≫ τ = f :=
  StatementNotions.exists_extension_circle f

/-- The second homotopy group is `ℤ/2`. -/
theorem homotopy_two : ∃ e : supercohomologySpace.X.PtSimplex 2 base → ZMod 2,
    e.Surjective ∧ ∀ f g fg i, Nonempty (PtSimplex.MulStruct f g fg i) ↔ e fg = e f + e g := by
  refine ⟨fun f => (simplexCocycle f.map).majorana 0 1 2, fun a => ?_,
    nonempty_mulStruct_two_iff⟩
  obtain ⟨x, hx, h⟩ := exists_isPointed_majorana a
  obtain ⟨f, rfl⟩ := exists_ptSimplex hx
  exact ⟨f, h⟩

/-- The third homotopy group is `ℤ/2`. -/
theorem homotopy_three : ∃ e : supercohomologySpace.X.PtSimplex 3 base → ZMod 2,
    e.Surjective ∧ ∀ f g fg i, Nonempty (PtSimplex.MulStruct f g fg i) ↔ e fg = e f + e g := by
  refine ⟨fun f => (simplexCocycle f.map).fermion 0 1 2 3, fun a => ?_,
    nonempty_mulStruct_three_iff⟩
  obtain ⟨x, hx, h⟩ := exists_isPointed_fermion a
  obtain ⟨f, rfl⟩ := exists_ptSimplex hx
  exact ⟨f, h⟩

/-- The fourth homotopy group is `ℂˣ`. -/
theorem homotopy_four : ∃ e : supercohomologySpace.X.PtSimplex 4 base → ℂˣ,
    e.Surjective ∧ ∀ f g fg i, Nonempty (PtSimplex.MulStruct f g fg i) ↔ e fg = e f * e g := by
  refine ⟨fun f => (simplexCocycle f.map).phase 0 1 2 3 4, fun a => ?_,
    nonempty_mulStruct_four_iff⟩
  obtain ⟨x, hx, h⟩ := exists_isPointed_phase a
  obtain ⟨f, rfl⟩ := exists_ptSimplex hx
  exact ⟨f, h⟩

/-- The homotopy groups of the other dimensions are trivial. -/
theorem homotopy_other {n : ℕ} (h2 : n + 1 ≠ 2) (h3 : n + 1 ≠ 3) (h4 : n + 1 ≠ 4)
    (f g fg : supercohomologySpace.X.PtSimplex (n + 1) base) (i : Fin (n + 1)) :
    Nonempty (PtSimplex.MulStruct f g fg i) :=
  nonempty_mulStruct (by omega) (by omega) (by omega)

end Homotopy

section Parity

open Simplicial

/-- A string of elements of `ℤ/2` is determined by its potential. -/
theorem potential_injective {n : SimplexCategoryᵒᵖ} {z w : BZTwo.{0}.X.obj n}
    (h : potential z = potential w) : z = w := by
  refine CategoryTheory.Functor.ext (fun _ => Subsingleton.elim (α := PUnit) _ _) fun i j f => ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  have key (z : BZTwo.{0}.X.obj n) : (@id Parity.{0} (z.map f)).down.toAdd =
      potential z j - potential z i := by
    have h1 : z.map (homOfLE (Fin.zero_le j)) = z.map (homOfLE (Fin.zero_le i)) ≫ z.map f := by
      rw [← z.map_comp]
      rfl
    exact eq_sub_of_add_eq (congrArg (fun w => w.down.toAdd) h1).symm
  exact ULift.ext _ _ (Multiplicative.toAdd.injective ((key z).trans
    ((congrArg₂ (· - ·) (congrFun h j) (congrFun h i)).trans (key w).symm)))

/-- Every function that vanishes on the first vertex is a potential. -/
theorem exists_potential {n : SimplexCategoryᵒᵖ} (p : Fin (n.unop.len + 1) → ZMod 2) :
    ∃ z : BZTwo.{0}.X.obj n, ∀ i, potential z i = p i - p 0 := by
  refine ⟨{ obj := fun _ => SingleObj.star _
            map := fun {i j} _ => (ULift.up (Multiplicative.ofAdd (p j - p i)) : Parity.{0})
            map_id := fun i => ULift.ext _ _ (congrArg Multiplicative.ofAdd (sub_self _))
            map_comp := fun {i j k} _ _ => ULift.ext _ _ (congrArg Multiplicative.ofAdd
              (sub_add_sub_cancel _ _ _).symm) }, fun i => rfl⟩

/-- Fermion parity acts freely. -/
theorem smul_injective {n : SimplexCategoryᵒᵖ} (x : supercohomologySpace.X.obj n) :
    Function.Injective fun z => HigherCat.smulApp BZTwo.X supercohomologySpace.X z x := by
  intro z w h
  refine potential_injective (funext fun i => ?_)
  have h1 := congrArg (fun y : Supersimplex (Fin (n.unop.len + 1)) => y.parity 0 i) h
  have h2 (z : BZTwo.{0}.X.obj n) : potential z 0 = 0 := by
    have := potential_map (𝟙 n) z 0
    simpa using this
  have h3 := add_left_cancel h1
  rwa [h2, h2, zero_add, zero_add] at h3

/-- The orbits of fermion parity are the twisted cocycles with their twist. -/
theorem exists_smul_eq_iff {n : SimplexCategoryᵒᵖ} (x y : Supersimplex (Fin (n.unop.len + 1))) :
    (∃ z, HigherCat.smulApp BZTwo.X supercohomologySpace.X (n := n) z x = y) ↔
      twist x.parity = twist y.parity ∧ x.majorana = y.majorana ∧ x.fermion = y.fermion ∧
        x.phase = y.phase := by
  have h2 : ∀ w : ZMod 2, w + w = 0 := by decide
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨?_, rfl, rfl, rfl⟩
    funext a b c
    change _ = (x.parity b c + (potential z b + potential z c)) +
      (x.parity a c + (potential z a + potential z c)) +
      (x.parity a b + (potential z a + potential z b))
    rw [twist]
    linear_combination -h2 (potential z a) - h2 (potential z b) - h2 (potential z c)
  · rintro ⟨ht, h3, h4, h5⟩
    obtain ⟨z, hz⟩ := exists_potential (n := n) fun i => x.parity 0 i + y.parity 0 i
    refine ⟨z, Supersimplex.ext (funext fun a => funext fun b => ?_) h3 h4 h5⟩
    change x.parity a b + (potential z a + potential z b) = y.parity a b
    rw [hz, hz]
    have h := congrFun (congrFun (congrFun ht 0) a) b
    simp only [twist] at h
    linear_combination h + h2 (y.parity 0 b) + h2 (y.parity 0 a) - h2 (x.parity 0 0) -
      h2 (y.parity 0 0)

/-- The orbits of fermion parity are the twisted cocycles. -/
theorem exists_smul_eq_iff_toSupercocycle {n : SimplexCategoryᵒᵖ}
    (x y : Supersimplex (Fin (n.unop.len + 1))) :
    (∃ z, HigherCat.smulApp BZTwo.X supercohomologySpace.X (n := n) z x = y) ↔
      x.toSupercocycle = y.toSupercocycle := by
  rw [exists_smul_eq_iff, Supercocycle.ext_iff, x.twistCocycle_eq, y.twistCocycle_eq]

/-- Every twisted cocycle is an orbit, as every twist on a simplex has a trivialisation. -/
theorem exists_toSupercocycle_eq {ι : Type} [Nonempty ι] (x : Supercocycle ⊤ ι) :
    ∃ y : Supersimplex ι, y.toSupercocycle = x := by
  obtain ⟨k⟩ := ‹Nonempty ι›
  refine ⟨{ x with
    parity := x.twistCocycle k
    twistCocycle_eq := ?_ }, rfl⟩
  funext a b c
  refine (CharTwo.add_eq_zero.1 (Eq.trans ?_ (x.twist_coboundary k a b c))).symm
  rw [twist]
  ring

/-- The layers of a simplex of the space. -/
def layers {n : ℕ} (x : supercohomologySpace.X _⦋n⦌) : Supersimplex (Fin (n + 1)) := x

/-- The twists of the simplices are the cocycles of degree two. -/
theorem exists_twist_eq_iff {n : ℕ} (t : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → ZMod 2) :
    (∃ x : supercohomologySpace.X _⦋n⦌, twist (layers x).parity = t) ↔
      ∀ a b c d, t b c d + t a c d + t a b d + t a b c = 0 := by
  refine ⟨?_, fun h => ⟨zeroWith (t 0), ?_⟩⟩
  · rintro ⟨x, rfl⟩
    exact twist_closed _
  · funext a b c
    refine CharTwo.add_eq_zero.1 (Eq.trans ?_ (h 0 a b c))
    change t 0 b c + t 0 a c + t 0 a b + t a b c = _
    ring

end Parity

section Law

variable {ι : Type}

/-- The ways to cut a string of vertices at `k` different vertices, the first of which is not before
the place `i`.  A vertex at which the string is cut lies on both sides, and the pieces go to the
two members of the pair in turn. -/
def cuts : ℕ → ℕ → List ι → List (List ι × List ι)
  | 0, _, l => [(l, [])]
  | k + 1, i, l => (List.range' i (l.length - i)).flatMap fun j =>
      (cuts k 1 (l.drop j)).map fun r => (l.take (j + 1) ++ r.2, r.1)

/-- Steenrod's product `u ∪ᵢ v` of cochains of any degrees. -/
def cup (i : ℕ) (u v : List ι → ZMod 2) (l : List ι) : ZMod 2 :=
  ((cuts (i + 1) 0 l).map fun r => u r.1 * v r.2).sum

/-- A function of three vertices as a cochain of degree two. -/
def two (n : ι → ι → ι → ZMod 2) : List ι → ZMod 2
  | [a, b, c] => n a b c
  | _ => 0

/-- A function of four vertices as a cochain of degree three. -/
def three (n : ι → ι → ι → ι → ZMod 2) : List ι → ZMod 2
  | [a, b, c, d] => n a b c d
  | _ => 0

/-- A function of five vertices as a cochain of degree four. -/
def four (n : ι → ι → ι → ι → ι → ZMod 2) : List ι → ZMod 2
  | [a, b, c, d, e] => n a b c d e
  | _ => 0

/-- The products in the coboundary of the phases are Steenrod's. -/
theorem cupOneSelf_eq (n : ι → ι → ι → ι → ZMod 2) (a b c d e f : ι) :
    cupOneSelf n a b c d e f = cup 1 (three n) (three n) [a, b, c, d, e, f] := by
  simp [cup, cuts, three, List.range', cupOneSelf, add_assoc]

/-- The products in the coboundary of the phases are Steenrod's. -/
theorem cupTwo_eq (n : ι → ι → ι → ι → ZMod 2) (q : ι → ι → ι → ι → ι → ZMod 2) (a b c d e f : ι) :
    cupTwo n q a b c d e f = cup 2 (three n) (four q) [a, b, c, d, e, f] := by
  simp [cup, cuts, three, four, List.range', cupTwo]
  ring

/-- The coboundary of the phases in the letters of Wang and Gu: `ω` is the twist, `n` the fermion
layer and `dn` its coboundary.  Both exponents of the fourth roots of unity are taken modulo two. -/
theorem phase_coboundary_printed {A : Subgroup ℂˣ} (x : Supercocycle A ι) (a b c d e f : ι) :
    let ω := x.twistCocycle
    let n := x.fermion
    let ν := x.phase
    let dn i j k l m := n j k l m - n i k l m + n i j l m - n i j k m + n i j k l
    ν b c d e f / ν a c d e f * ν a b d e f / ν a b c e f * ν a b c d f / ν a b c d e =
      (-1) ^ (cup 0 (two ω) (three n) [a, b, c, d, e, f] +
          cup 1 (three n) (three n) [a, b, c, d, e, f] +
          cup 2 (three n) (four dn) [a, b, c, d, e, f] + ω a b d * dn b c d e f).val *
        (-1) ^ (dn a c d e f * dn a b c d f +
          ω a c d * (dn a b c e f + dn a b c d f + dn a b c d e)).val *
        imaginaryUnit ^ (dn a b c e f * dn a b c d e).val *
        (-imaginaryUnit) ^ ((dn b c d e f + dn a c d e f + dn a b d e f) * dn a b c d f).val := by
  intro ω n ν dn
  have hd : fermionCoboundary x.twistCocycle x.majorana = dn := by
    funext i j k l m
    refine (x.fermion_coboundary i j k l m).symm.trans ?_
    simp only [dn, n, sub_eq_add_neg, neg_eq_self]
  have h0 : cup 0 (two ω) (three n) [a, b, c, d, e, f] = ω a b c * n c d e f := by
    simp [cup, cuts, two, three, List.range']
  refine (x.phase_coboundary a b c d e f).trans ?_
  rw [phaseCoboundary, h0, ← cupOneSelf_eq, ← cupTwo_eq, hd]

/-- The absolute value of a phase. -/
noncomputable def absolute : ℂˣ →* ℂˣ :=
  Units.map ((Complex.ofRealHom : ℝ →* ℂ).comp (normHom (α := ℂ)))

theorem norm_div_absolute (z : ℂˣ) : ‖((z / absolute z : ℂˣ) : ℂ)‖ = 1 := by
  have h : ‖(z : ℂ)‖ ≠ 0 := norm_ne_zero_iff.2 z.ne_zero
  simp [absolute, h]

/-- The coboundary of the phases has absolute value one. -/
theorem absolute_phaseCoboundary (t : ι → ι → ι → ZMod 2) (n : ι → ι → ι → ι → ZMod 2)
    (q : ι → ι → ι → ι → ι → ZMod 2) (a b c d e f : ι) :
    absolute (phaseCoboundary t n q a b c d e f) = 1 := by
  refine Units.ext ?_
  simp [absolute, phaseCoboundary, imaginaryUnit]

/-- Phases in the unit circle are enough: the absolute values of the phases of a cocycle form a
cocycle of their own, and on a simplex this is a coboundary. -/
theorem exists_norm_phase_eq_one [Nonempty ι] (x : Supersimplex ι) :
    ∃ (y : Supersimplex ι) (r : ι → ι → ι → ι → ℂˣ), y.parity = x.parity ∧
      y.majorana = x.majorana ∧ y.fermion = x.fermion ∧
      (∀ a b c d e, ‖(y.phase a b c d e : ℂ)‖ = 1) ∧
      ∀ a b c d e, x.phase a b c d e = y.phase a b c d e *
        (r b c d e / r a c d e * r a b d e / r a b c e * r a b c d) := by
  obtain ⟨k⟩ := ‹Nonempty ι›
  have h (a b c d e f : ι) := (congrArg absolute (x.coboundary_phase a b c d e f)).trans
    (absolute_phaseCoboundary _ _ _ a b c d e f)
  simp only [map_mul, map_div] at h
  refine ⟨{ x with
    phase := fun a b c d e => x.phase a b c d e / absolute (x.phase a b c d e)
    phase_coboundary := fun a b c d e f => ?_ }, fun a b c d => absolute (x.phase k a b c d),
    rfl, rfl, rfl, fun a b c d e => norm_div_absolute _, fun a b c d e => ?_⟩
  · have key (a b c d e f a' b' c' d' e' f' : Additive ℂˣ) :
        a - a' - (b - b') + (c - c') - (d - d') + (e - e') - (f - f') =
          a - b + c - d + e - f - (a' - b' + c' - d' + e' - f') := by abel
    have h' := congrArg₂ (· / ·) (x.phase_coboundary a b c d e f) (h a b c d e f)
    rw [div_one] at h'
    exact (key _ _ _ _ _ _ _ _ _ _ _ _).trans h'
  · have key (u a b c d e f : Additive ℂˣ) : u = u - a + (b - c + d - e + f) +
        (a - b + c - d + e - f) := by abel
    exact (key _ _ _ _ _ _ _).trans ((congrArg (_ * ·) (h k a b c d e)).trans (mul_one _))

/-- The group of phases of Wang and Gu: the unit circle. -/
noncomputable def circle : Subgroup ℂˣ :=
  Circle.toUnits.range

theorem mem_circle {z : ℂˣ} : z ∈ circle ↔ ‖(z : ℂ)‖ = 1 := by
  constructor
  · rintro ⟨w, rfl⟩
    exact Circle.norm_coe w
  · intro h
    exact ⟨⟨z, mem_sphere_zero_iff_norm.2 h⟩, Units.ext rfl⟩

/-- The cocycles of Wang and Gu give all others: a cocycle is one with phases in the unit circle and
the same twist and lower layers, up to the coboundary of a cochain of degree three. -/
theorem exists_circle [Nonempty ι] (x : Supercocycle ⊤ ι) :
    ∃ (y : Supercocycle circle ι) (r : ι → ι → ι → ι → ℂˣ), y.twistCocycle = x.twistCocycle ∧
      y.majorana = x.majorana ∧ y.fermion = x.fermion ∧
      ∀ a b c d e, x.phase a b c d e = y.phase a b c d e *
        (r b c d e / r a c d e * r a b d e / r a b c e * r a b c d) := by
  obtain ⟨x, rfl⟩ := exists_toSupercocycle_eq x
  obtain ⟨y, r, h1, h2, h3, h4, h5⟩ := exists_norm_phase_eq_one x
  exact ⟨{ y.toSupercocycle with phase_mem := fun a b c d e => mem_circle.2 (h4 a b c d e) }, r,
    y.twistCocycle_eq.trans ((congrArg twist h1).trans x.twistCocycle_eq.symm), h2, h3, h5⟩

/-- Phases in the trivial group are trivial. -/
theorem phase_eq_one (x : Supercocycle ⊥ ι) : x.phase = 1 := by
  funext a b c d e
  exact Subgroup.mem_bot.1 (x.phase_mem a b c d e)

/-- The twists are the cocycles of degree two, and so are the Majorana layers, for every group of
phases. -/
theorem exists_supercocycle_iff (A : Subgroup ℂˣ) (t : ι → ι → ι → ZMod 2) :
    List.TFAE [∃ x : Supercocycle A ι, x.twistCocycle = t, ∃ x : Supercocycle A ι, x.majorana = t,
      ∀ a b c d, t b c d + t a c d + t a b d + t a b c = 0] := by
  tfae_have 1 → 3 := by
    rintro ⟨x, rfl⟩
    exact x.twist_coboundary
  tfae_have 2 → 3 := by
    rintro ⟨x, rfl⟩
    exact x.majorana_coboundary
  have key (h : ∀ a b c d, t b c d + t a c d + t a b d + t a b c = 0) :
      ∃ x : Supercocycle A ι, x.twistCocycle = t ∧ x.majorana = t :=
    ⟨{ twistCocycle := t
       majorana := t
       fermion := 0
       phase := 1
       twist_coboundary := h
       majorana_coboundary := h
       fermion_coboundary := fun _ _ _ _ _ => by simp [fermionCoboundary, CharTwo.add_self_eq_zero]
       phase_coboundary := fun _ _ _ _ _ _ => by
        simp [phaseCoboundary, cupOneSelf, cupTwo, fermionCoboundary, CharTwo.add_self_eq_zero] },
      rfl, rfl⟩
  tfae_have 3 → 1 := fun h => (key h).imp fun _ h => h.1
  tfae_have 3 → 2 := fun h => (key h).imp fun _ h => h.2
  tfae_finish

end Law

section Differentials

open Simplicial

/-- A cocycle on the simplex with vertices in a group comes from the classifying space of the group
if translations change it by fermion parity only. -/
def Descends {Q : Type} [Add Q] (x : Supersimplex Q) : Prop :=
  ∀ g : Q, ∃ p, pullback (g + ·) x = translate p x

/-- The square of the generator of the cohomology of `Bℤ/2`. -/
def square (a b c : ZMod 2) : ZMod 2 := (b - a) * (c - b)

/-- The third power of the generator of the cohomology of `Bℤ/2`. -/
def cube (a b c d : ZMod 2) : ZMod 2 := (b - a) * (c - b) * (d - c)

/-- An invariant cocycle on the vertices of `Bℤ/2` does not have the square of the generator as its
Majorana layer, as long as the twist is constant. -/
theorem majorana_ne_square {x : Supersimplex (ZMod 2)}
    (hf : ∀ a b c d, x.fermion (1 + a) (1 + b) (1 + c) (1 + d) = x.fermion a b c d) {r : ZMod 2}
    (ht : twist x.parity = fun _ _ _ => r) : x.majorana ≠ square := by
  intro hm
  have h (a b c d e : ZMod 2) : x.fermion b c d e + x.fermion a c d e + x.fermion a b d e +
      x.fermion a b c e + x.fermion a b c d = (r + square a b c) * square c d e := by
    refine (x.coboundary_fermion a b c d e).trans ?_
    rw [fermionCoboundary, ht, hm]
  have e0 := h 0 1 0 1 0
  have e1 := h 0 0 0 1 0
  have e2 := h 0 1 0 0 0
  have e3 := h 0 1 1 1 0
  have i1 : x.fermion 1 0 1 0 = x.fermion 0 1 0 1 := hf 0 1 0 1
  have i2 : x.fermion 1 0 0 0 = x.fermion 0 1 1 1 := hf 0 1 1 1
  have i3 : x.fermion 1 1 1 0 = x.fermion 0 0 0 1 := hf 0 0 0 1
  rw [i1] at e0
  rw [i2] at e2
  rw [i3] at e3
  generalize x.fermion 0 1 0 1 = f1, x.fermion 0 0 1 0 = f2, x.fermion 0 1 1 0 = f3,
    x.fermion 0 1 0 0 = f4, x.fermion 0 0 0 0 = f5, x.fermion 0 0 0 1 = f6,
    x.fermion 0 1 1 1 = f7 at e0 e1 e2 e3
  clear h ht
  revert r f1 f2 f3 f4 f5 f6 f7
  decide

/-- An invariant cocycle on the vertices of `Bℤ/2` without a Majorana layer does not have the third
power of the generator as its fermion layer, as long as the twist is constant. -/
theorem fermion_ne_cube {x : Supersimplex (ZMod 2)} (hf : ∀ a b c d e,
    x.phase (1 + a) (1 + b) (1 + c) (1 + d) (1 + e) = x.phase a b c d e) {r : ZMod 2}
    (ht : twist x.parity = fun _ _ _ => r) (hm : x.majorana = 0) : x.fermion ≠ cube := by
  intro hn
  have hq (t : ZMod 2 → ZMod 2 → ZMod 2 → ZMod 2) : fermionCoboundary t 0 = 0 := by
    funext a b c d e
    exact mul_zero _
  have h (a b c d e f : ZMod 2) : x.phase b c d e f / x.phase a c d e f * x.phase a b d e f /
      x.phase a b c e f * x.phase a b c d f / x.phase a b c d e =
      (-1) ^ (r * cube c d e f + cupOneSelf cube a b c d e f).val := by
    refine (x.coboundary_phase a b c d e f).trans ?_
    rw [ht, hm, hn, hq]
    simp [phaseCoboundary, cupTwo]
  have e := congrArg₂ (· * ·) (congrArg₂ (· * ·) (h 0 1 0 1 0 1) (h 0 1 1 0 0 1))
    (congrArg₂ (· * ·) (h 0 1 1 0 1 0) (h 0 1 0 1 1 0))
  have i0 : x.phase 1 0 1 0 1 = x.phase 0 1 0 1 0 := hf 0 1 0 1 0
  have i1 : x.phase 1 1 0 0 1 = x.phase 0 0 1 1 0 := hf 0 0 1 1 0
  have i2 : x.phase 1 1 0 1 0 = x.phase 0 0 1 0 1 := hf 0 0 1 0 1
  have i3 : x.phase 1 0 1 1 0 = x.phase 0 1 0 0 1 := hf 0 1 0 0 1
  have key (a b c d e f g i : Additive ℂˣ) :
      a - b + c - d + e - a + (f - d + d - c + c - g) + (b - a + a - i + g - c +
        (d - f + i - a + a - e)) = 0 := by abel
  rw [i0, i1, i2, i3] at e
  have e' := (key (.ofMul (x.phase 0 1 0 1 0)) (.ofMul (x.phase 0 0 1 0 1))
    (.ofMul (x.phase 0 1 1 0 1)) (.ofMul (x.phase 0 1 0 0 1)) (.ofMul (x.phase 0 1 0 1 1))
    (.ofMul (x.phase 0 0 1 1 0)) (.ofMul (x.phase 0 1 1 0 0))
    (.ofMul (x.phase 0 1 1 1 0))).symm.trans (congrArg Additive.ofMul e)
  have h2 : ∀ r : ZMod 2, r = 0 ∨ r = 1 := by decide
  rcases h2 r with rfl | rfl
  · have e'' : (1 : ℂˣ) = (-1) ^ 1 * (-1) ^ 0 * ((-1) ^ 0 * (-1) ^ 0) := e'
    simp [Units.ext_iff] at e''
    norm_num at e''
  · have e'' : (1 : ℂˣ) = (-1) ^ 0 * (-1) ^ 0 * ((-1) ^ 1 * (-1) ^ 0) := e'
    simp [Units.ext_iff] at e''
    norm_num at e''

/-- The square of the generator is a Majorana layer on `Bℤ/2` for the twist given by itself, and not
without a twist. -/
theorem exists_majorana_iff (c : ZMod 2) : (∃ x : Supersimplex (ZMod 2), Descends x ∧
    (twist x.parity = fun a b d => c * square a b d) ∧ x.majorana = square) ↔ c = 1 := by
  constructor
  · rintro ⟨x, hx, ht, hm⟩
    by_contra hc
    obtain rfl : c = 0 := by
      clear ht
      revert c
      decide
    refine majorana_ne_square (r := 0) (fun a b c d => ?_) ?_ hm
    · obtain ⟨p, hp⟩ := hx 1
      exact congrArg (fun y => y.fermion a b c d) hp
    · exact ht.trans (funext fun _ => funext fun _ => funext fun _ => zero_mul _)
  · rintro rfl
    have hq : fermionCoboundary (twist fun a b : ZMod 2 => a * (b - a)) square = 0 := by
      funext a b c d e
      revert a b c d e
      unfold fermionCoboundary twist
      decide
    refine ⟨{
      parity := fun a b => a * (b - a)
      twistCocycle := _
      twist_coboundary := twist_closed _
      twistCocycle_eq := rfl
      majorana := square
      fermion := 0
      phase := 1
      majorana_coboundary := by decide
      fermion_coboundary := by decide
      phase_coboundary := fun a b c d e f => by
        rw [hq]
        simp [phaseCoboundary, cupOneSelf, cupTwo] }, fun g => ⟨fun a => g * a, ?_⟩, ?_, rfl⟩
    · refine Supersimplex.ext ?_ ?_ rfl rfl
      · revert g
        simp only [pullback, translate]
        decide
      · revert g
        simp only [pullback, translate]
        decide
    · unfold twist
      dsimp only
      decide

/-- The third power of the generator is a fermion layer on `Bℤ/2` for the twist given by the square,
and not without a twist. -/
theorem exists_fermion_iff (c : ZMod 2) : (∃ x : Supersimplex (ZMod 2), Descends x ∧
    (twist x.parity = fun a b d => c * square a b d) ∧ x.majorana = 0 ∧ x.fermion = cube) ↔
      c = 1 := by
  have hq (t : ZMod 2 → ZMod 2 → ZMod 2 → ZMod 2) : fermionCoboundary t 0 = 0 := by
    funext a b c d e
    exact mul_zero _
  constructor
  · rintro ⟨x, hx, ht, hm, hn⟩
    by_contra hc
    obtain rfl : c = 0 := by
      clear ht
      revert c
      decide
    refine fermion_ne_cube (r := 0) (fun a b c d e => ?_) ?_ hm hn
    · obtain ⟨p, hp⟩ := hx 1
      exact congrArg (fun y => y.phase a b c d e) hp
    · exact ht.trans (funext fun _ => funext fun _ => funext fun _ => zero_mul _)
  · rintro rfl
    refine ⟨{
      parity := fun a b => a * (b - a)
      twistCocycle := _
      twist_coboundary := twist_closed _
      twistCocycle_eq := rfl
      majorana := 0
      fermion := cube
      phase := 1
      majorana_coboundary := by decide
      fermion_coboundary := by decide
      phase_coboundary := fun a b c d e f => by
        have h : ∀ a b c d e f : ZMod 2, twist (fun a b => a * (b - a)) a b c * cube c d e f +
            cupOneSelf cube a b c d e f = 0 := by
          unfold cupOneSelf twist
          decide
        rw [hq]
        simp [phaseCoboundary, cupTwo, h] }, fun g => ⟨fun a => g * a, ?_⟩, ?_, rfl, rfl⟩
    · refine Supersimplex.ext ?_ rfl ?_ rfl
      · revert g
        simp only [pullback, translate]
        decide
      · revert g
        simp only [pullback, translate]
        decide
    · unfold twist
      dsimp only
      decide

/-- The twist is itself a Majorana layer, with no fermion layer and trivial phases.  These cocycles
are a class of the point. -/
theorem exists_majorana_twist {ι : Type} (p : ι → ι → ZMod 2) : ∃ x : Supersimplex ι,
    x.parity = p ∧ x.majorana = twist p ∧ x.fermion = 0 ∧ x.phase = 1 :=
  ⟨ofTwist p, rfl, rfl, rfl, rfl⟩

/-- The cocycle on the vertices of `Bℤ/2` of a map to the space. -/
theorem exists_cocycle (f : BZTwo.{0}.X ⟶ supercohomologySpace.X) : ∃ x : Supersimplex (ZMod 2),
    pullback (1 + ·) x = x ∧ (∃ r, twist x.parity = fun _ _ _ => r) ∧
      (∀ v : Fin 3 → ZMod 2, x.majorana (v 0) (v 1) (v 2) =
        (layers (f.app (op ⦋2⦌) (word v))).majorana 0 1 2) ∧
      ∀ v : Fin 4 → ZMod 2, x.fermion (v 0) (v 1) (v 2) (v 3) =
        (layers (f.app (op ⦋3⦌) (word v))).fermion 0 1 2 3 := by
  let R : MonotoneFamily (ZMod 2) :=
    { val := fun {n} v => f.app (op ⦋n⦌) (word v)
      val_comp := fun {m n} v φ hφ => congrArg (fun h => h (word v))
        (f.naturality (SimplexCategory.mkHom ⟨φ, hφ⟩ : ⦋m⦌ ⟶ ⦋n⦌).op) }
  have h : pullback (1 + ·) R.cocycle = R.cocycle :=
    (R.cocycle_comap _).symm.trans (MonotoneFamily.cocycle_congr fun {n} v =>
      congrArg (f.app (op ⦋n⦌)) (word_eq fun i j => add_sub_add_left_eq_sub _ _ _))
  refine ⟨R.cocycle, h, ⟨R.cocycle.parity 0 0, ?_⟩, fun v => ?_, fun v => ?_⟩
  · have h2 : ∀ p : ZMod 2 → ZMod 2 → ZMod 2, (∀ a b, p (1 + a) (1 + b) = p a b) →
        ∀ a b c, p b c + p a c + p a b = p 0 0 := by decide
    funext a b c
    exact h2 R.cocycle.parity (fun a b => congrArg (fun y => y.parity a b) h) a b c
  · exact congrArg (fun w => (R.val w).majorana 0 1 2) (funext fun i => by fin_cases i <;> rfl)
  · exact congrArg (fun w => (R.val w).fermion 0 1 2 3) (funext fun i => by fin_cases i <;> rfl)

/-- The first k-invariant of the space is `Sq²`: no map from `Bℤ/2` has the square of the generator
as its Majorana layer. -/
theorem not_exists_majorana_eq_square :
    ¬ ∃ f : BZTwo.{0}.X ⟶ supercohomologySpace.X, ∀ v : Fin 3 → ZMod 2,
      (layers (f.app (op ⦋2⦌) (word v))).majorana 0 1 2 = square (v 0) (v 1) (v 2) := by
  rintro ⟨f, hf⟩
  obtain ⟨x, hx, ⟨r, ht⟩, hm, -⟩ := exists_cocycle f
  refine majorana_ne_square (fun a b c d => congrArg (fun y => y.fermion a b c d) hx) ht ?_
  funext a b c
  exact (hm ![a, b, c]).trans (hf ![a, b, c])

/-- So is the second: no map from `Bℤ/2` without a Majorana layer has the third power of the
generator as its fermion layer. -/
theorem not_exists_fermion_eq_cube :
    ¬ ∃ f : BZTwo.{0}.X ⟶ supercohomologySpace.X, (∀ v : Fin 3 → ZMod 2,
      (layers (f.app (op ⦋2⦌) (word v))).majorana 0 1 2 = 0) ∧ ∀ v : Fin 4 → ZMod 2,
        (layers (f.app (op ⦋3⦌) (word v))).fermion 0 1 2 3 = cube (v 0) (v 1) (v 2) (v 3) := by
  rintro ⟨f, hf, hf'⟩
  obtain ⟨x, hx, ⟨r, ht⟩, hm, hn⟩ := exists_cocycle f
  refine fermion_ne_cube (fun a b c d e => congrArg (fun y => y.phase a b c d e) hx) ht ?_ ?_
  · funext a b c
    exact (hm ![a, b, c]).trans (hf ![a, b, c])
  · funext a b c d
    exact (hn ![a, b, c, d]).trans (hf' ![a, b, c, d])

/-- The twist is itself the Majorana layer of a map of superspaces: `Sq² + t` vanishes on it. -/
theorem exists_hom_majorana_eq_twist : ∃ h : supercohomologySpace ⟶ supercohomologySpace,
    ∀ (n : ℕ) (x : supercohomologySpace.X _⦋n⦌),
      (layers (h.hom.app (op ⦋n⦌) x)).majorana = twist (layers x).parity :=
  ⟨{ hom := { app := fun _ => ↾fun x => ofTwist (parity x) }
     isModHom := (HigherCat.isModHom_iff_smulApp BZTwo.X _ _ _).2 fun _ _ _ =>
      Supersimplex.ext rfl (twist_add _ _) rfl rfl }, fun _ _ => rfl⟩

/-- The phases are not bounded by the lower layers: every dimension has infinitely many simplices. -/
theorem infinite_simplices {n : SimplexCategoryᵒᵖ} : Infinite (supercohomologySpace.X.obj n) := by
  let x (k : ℕ) : Supersimplex (Fin (n.unop.len + 1)) :=
    { parity := 0
      twistCocycle := 0
      twist_coboundary := by simp
      twistCocycle_eq := by
        funext a b c
        simp [twist]
      majorana := 0
      fermion := 0
      phase := fun _ _ _ _ _ => Units.mk0 (k + 1 : ℂ) (Nat.cast_add_one_ne_zero k)
      majorana_coboundary := by simp
      fermion_coboundary := by simp [fermionCoboundary]
      phase_coboundary := by simp [phaseCoboundary, fermionCoboundary, cupOneSelf, cupTwo] }
  refine Infinite.of_injective x fun k l h => ?_
  have e := congrArg (fun y : Supersimplex _ => (y.phase 0 0 0 0 0 : ℂ)) h
  simpa [x] using e

/-- On a simplex the phases are unobstructed: they exist for all lower layers. -/
theorem exists_phase {ι : Type} [Nonempty ι] (p : ι → ι → ZMod 2) (m : ι → ι → ι → ZMod 2)
    (hm : ∀ a b c d, m b c d + m a c d + m a b d + m a b c = 0) (n : ι → ι → ι → ι → ZMod 2)
    (hn : ∀ a b c d e, n b c d e + n a c d e + n a b d e + n a b c e + n a b c d =
      fermionCoboundary (twist p) m a b c d e) :
    ∃ x : Supersimplex ι, x.parity = p ∧ x.majorana = m ∧ x.fermion = n := by
  have hc := phaseCoboundary_closed (twist_closed p) hm hn
  generalize hu : phaseCoboundary (twist p) n (fermionCoboundary (twist p) m) = u at hc
  let y (v : Fin 6 → ι) : Additive ℂˣ := .ofMul (u (v 0) (v 1) (v 2) (v 3) (v 4) (v 5))
  have hy (v : Fin 7 → ι) : coboundary y v = 0 := by
    rw [Cochain.eta_seven v, coboundary_five]
    exact hc (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)
  obtain ⟨k⟩ := ‹Nonempty ι›
  refine ⟨{
    parity := p
    twistCocycle := _
    twist_coboundary := twist_closed _
    twistCocycle_eq := rfl
    majorana := m
    fermion := n
    phase := fun a b c d e => (y (Fin.cons k ![a, b, c, d, e])).toMul
    majorana_coboundary := hm
    fermion_coboundary := hn
    phase_coboundary := fun a b c d e f => ?_ }, rfl, rfl, rfl⟩
  have h := coboundary_cons y k ![a, b, c, d, e, f]
  rw [hy, sub_zero, coboundary_four] at h
  rw [hu]
  exact h

end Differentials

section Values

open Simplicial

/-- All maps from `Bℤ/2` to the space are homotopic. -/
theorem subsingleton_homotopyClass_BZTwo :
    Subsingleton (HigherCat.HomotopyClass BZTwo.{0}.X supercohomologySpace.X) :=
  FurtherProofs.EmergentFermions.subsingleton_homotopyClass_BZTwo

/-- There are sixteen classes of maps of superspaces from the point. -/
theorem card_point : Nat.card
    (SSet.π₀ (Superspace.mapSpace (classifyingSuperspace .point) supercohomologySpace)) = 16 :=
  FurtherProofs.EmergentFermions.card_point

end Values

end StatementNotions.SupercohomologySpaceSanity

namespace Supplements.SupercohomologySpaceSanity

open StatementNotions StatementNotions.SupercohomologySpaceSanity Supercocycle Supersimplex Cochain

section Picard

open CategoryTheory HigherFusion Simplicial SSet TensorCat

/-- The second homotopy group is the Brauer–Wall group of the complex numbers, whose elements are
the invertible module categories over `sVect` up to equivalence. -/
theorem homotopy_two_brauerWall :
    ∃ e : supercohomologySpace.X.PtSimplex 2 base → BrauerWallGroup ℂ,
      e.Surjective ∧ ∀ f g fg i, Nonempty (PtSimplex.MulStruct f g fg i) ↔ e fg = e f * e g := by
  obtain ⟨a⟩ := BrauerWall.nonempty_mulEquiv_complex
  obtain ⟨e, he, h⟩ := homotopy_two
  refine ⟨fun f => a.symm (Multiplicative.ofAdd (e f)), a.symm.surjective.comp he,
    fun f g fg i => (h f g fg i).trans ?_⟩
  rw [← map_mul, a.symm.injective.eq_iff]
  exact Iff.rfl

/-- The third homotopy group is the group of invertible super vector spaces up to isomorphism. -/
theorem homotopy_three_invertibleClasses :
    ∃ e : supercohomologySpace.X.PtSimplex 3 base → InvertibleClasses (SuperVec ℂ).1,
      e.Surjective ∧ ∀ f g fg i, Nonempty (PtSimplex.MulStruct f g fg i) ↔ e fg = e f * e g := by
  let a : Multiplicative (ZMod 2) ≃* InvertibleClasses (SuperVec ℂ).1 :=
    VecG.invertibleClassesEquiv ℂ _
  obtain ⟨e, he, h⟩ := homotopy_three
  refine ⟨fun f => a (Multiplicative.ofAdd (e f)), a.surjective.comp he,
    fun f g fg i => (h f g fg i).trans ?_⟩
  rw [← map_mul, a.injective.eq_iff]
  exact Iff.rfl

/-- There are as many classes of maps of superspaces from the point as minimal non-degenerate
extensions of `sVect`. -/
theorem card_point_eq_card_minimalMext : Nat.card
    (SSet.π₀ (Superspace.mapSpace (classifyingSuperspace .point) supercohomologySpace)) =
      Nat.card (MinimalMext SVec.1) :=
  card_point.trans MinimalMextSanity.card_minimalMext_sVec.symm

attribute [local instance] NondegenerateBraidedFusionCat.category
  NondegenerateBraidedFusionCat.preadditive NondegenerateBraidedFusionCat.linear
  NondegenerateBraidedFusionCat.monoidalCategory NondegenerateBraidedFusionCat.braidedCategory
  SuperBraidedFusionCat.category SuperBraidedFusionCat.preadditive SuperBraidedFusionCat.linear
  SuperBraidedFusionCat.monoidalCategory SuperBraidedFusionCat.braidedCategory
  SuperBraidedFusionCat.embBraided SuperBraidedFusionCat.isFusion in
/-- There are as many classes of maps of superspaces from the point as elements of the kernel of the
map `[C] ↦ [C ⊠ sVect]` from the Witt group to the super Witt group.  For the component of `sVect`
in the Witt space this holds because the fixed points of fermion parity on the Witt space are the
non-degenerate braided fusion categories, so that those on the component become trivial over
`sVect`. -/
theorem exists_card_point_eq_card_ker :
    ∃ S : WittGroup.{0, 0} ℂ →* SuperWittGroup.{0, 0} ℂ,
      (∀ (C : NondegenerateBraidedFusionCat.{0, 0} ℂ) (P : SuperBraidedFusionCat.{0, 0} ℂ),
        IsSuperization ℂ C.Obj P.emb → S (.mk C) = PresentedGroup.of P) ∧
      Nat.card (SSet.π₀ (Superspace.mapSpace (classifyingSuperspace .point)
        supercohomologySpace)) = Nat.card S.ker := by
  obtain ⟨S, hS⟩ := exists_hom_superWitt ℂ
  obtain ⟨K, hK, -, hcard, -⟩ := exists_subgroup_isCyclic_card_sixteen.{0, 0}
    (fun C : NondegenerateBraidedFusionCat.{0, 0} ℂ => S (WittGroup.mk C) = 1)
    (fun _ => NondegenerateBraidedFusionCat.orderOf_wittClass_of_isIsingBraided)
    (fun _ => map_of_eq_one_iff_mem_zpowers S hS)
  have hker : S.ker = K := by
    ext x
    obtain ⟨C, rfl⟩ := WittGroup.mk_surjective x
    rw [MonoidHom.mem_ker, hK]
  exact ⟨S, hS, card_point.trans (hcard.symm.trans (by rw [hker]))⟩

end Picard

variable {ι : Type}

/-- The coboundary of the phases with other exponents of `i` and `-i`: the sums in them are sums of
the natural numbers `0` and `1`, not taken modulo two. -/
noncomputable def liftedPhaseCoboundary (t : ι → ι → ι → ZMod 2) (n : ι → ι → ι → ι → ZMod 2)
    (q : ι → ι → ι → ι → ι → ZMod 2) (a b c d e f : ι) : ℂˣ :=
  (-1) ^ (t a b c * n c d e f + cupOneSelf n a b c d e f + cupTwo n q a b c d e f +
      t a b d * q b c d e f).val *
    (-1) ^ (q a c d e f * q a b c d f +
      t a c d * (q a b c e f + q a b c d f + q a b c d e)).val *
    imaginaryUnit ^ ((q a b c e f).val * (q a b c d e).val) *
    (-imaginaryUnit) ^
      (((q b c d e f).val + (q a c d e f).val + (q a b d e f).val) * (q a b c d f).val)

/-- The exponents have to be taken modulo two.  Some lower layers on a simplex with seven vertices,
over which there are phases, have none that satisfy the law with lifted sums on all its faces. -/
theorem exists_not_liftedPhaseCoboundary : ∃ x : Supersimplex (Fin 7),
    ∀ ν : Fin 7 → Fin 7 → Fin 7 → Fin 7 → Fin 7 → ℂˣ, ¬ ∀ i : Fin 7,
      let v := i.succAbove
      ν (v 1) (v 2) (v 3) (v 4) (v 5) / ν (v 0) (v 2) (v 3) (v 4) (v 5) *
          ν (v 0) (v 1) (v 3) (v 4) (v 5) / ν (v 0) (v 1) (v 2) (v 4) (v 5) *
          ν (v 0) (v 1) (v 2) (v 3) (v 5) / ν (v 0) (v 1) (v 2) (v 3) (v 4) =
        liftedPhaseCoboundary (twist x.parity) x.fermion
          (fermionCoboundary (twist x.parity) x.majorana) (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) := by
  let p (a b : Fin 7) : ZMod 2 := if a = 2 ∧ b = 3 then 1 else 0
  let r (a b : Fin 7) : ZMod 2 := if a = 0 ∧ b = 1 ∨ a = 3 ∧ b = 5 then 1 else 0
  obtain ⟨x, hp, hm, hn⟩ := exists_phase p (twist r) (twist_closed r)
    (fermionCoboundary (twist p) (twist r) 0) (fun a b c d e => by
      refine (CharTwo.add_eq_zero.1 (Eq.trans ?_
        (fermionCoboundary_closed (twist_closed p) (twist_closed r) 0 a b c d e))).symm
      ring)
  refine ⟨x, fun ν h => ?_⟩
  rw [hp, hm, hn] at h
  let c (v : Fin 5 → Fin 7) : Additive ℂˣ := .ofMul (ν (v 0) (v 1) (v 2) (v 3) (v 4))
  let root (i j k l : ℕ) : Additive ℂˣ :=
    .ofMul ((-1) ^ i * (-1) ^ j * imaginaryUnit ^ k * (-imaginaryUnit) ^ l)
  have e0 : coboundary c ![1, 2, 3, 4, 5, 6] = root 1 0 1 0 :=
    (coboundary_four c 1 2 3 4 5 6).trans (congrArg Additive.ofMul (h 0))
  have e1 : coboundary c ![0, 2, 3, 4, 5, 6] = root 0 0 1 0 :=
    (coboundary_four c 0 2 3 4 5 6).trans (congrArg Additive.ofMul (h 1))
  have e2 : coboundary c ![0, 1, 3, 4, 5, 6] = root 0 0 1 0 :=
    (coboundary_four c 0 1 3 4 5 6).trans (congrArg Additive.ofMul (h 2))
  have e3 : coboundary c ![0, 1, 2, 4, 5, 6] = root 0 0 0 0 :=
    (coboundary_four c 0 1 2 4 5 6).trans (congrArg Additive.ofMul (h 3))
  have e4 : coboundary c ![0, 1, 2, 3, 5, 6] = root 0 1 0 0 :=
    (coboundary_four c 0 1 2 3 5 6).trans (congrArg Additive.ofMul (h 4))
  have e5 : coboundary c ![0, 1, 2, 3, 4, 6] = root 0 0 0 0 :=
    (coboundary_four c 0 1 2 3 4 6).trans (congrArg Additive.ofMul (h 5))
  have e6 : coboundary c ![0, 1, 2, 3, 4, 5] = root 0 0 0 3 :=
    (coboundary_four c 0 1 2 3 4 5).trans (congrArg Additive.ofMul (h 6))
  have key := coboundary_coboundary c ![0, 1, 2, 3, 4, 5, 6]
  simp only [coboundary_five, e0, e1, e2, e3, e4, e5, e6] at key
  have key' := congrArg (fun u : Additive ℂˣ => (u.toMul : ℂ)) key
  have h1 : Complex.I * (-Complex.I) ^ 3 = -1 := by
    linear_combination (1 - Complex.I ^ 2) * Complex.I_mul_I
  simp [root, imaginaryUnit, h1] at key'
  norm_num at key'

end Supplements.SupercohomologySpaceSanity
