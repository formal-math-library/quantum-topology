import Canon.Jacobi.FullOpenAlgebra
import Canon.Jacobi.MarkedOpenDiagram
import Canon.Topology.Knot.Kontsevich.HorizontalChord
import Canon.ChordDiagram.HorizontalChordAlgebra
import Canon.Topology.Knot.Kontsevich.KZ
import Canon.Topology.Knot.FiniteType.ChordDiagram.Operations
import Canon.CategoryTheory.Monoidal.Braided.Coboundary
import Canon.Algebra.Lie.BakerCampbellHausdorff
import Mathlib.Algebra.SkewMonoidAlgebra.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Canon.Topology.Knot.FiniteType.WeightSystem
import Canon.Topology.Knot.FiniteType.StringLink
import Canon.Topology.ThreeManifold.HomologySphere.WeightSystem
import Canon.Topology.ThreeManifold.HomologySphere.Vogel
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Nilpotent.Exp


noncomputable section

open scoped Manifold

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "𝒪" l => (LinkPattern.ofCircles l : LinkPattern 𝓘(ℝ, ℝ³) ℝ³)

namespace JacobiDiagram

variable {X : TangleSkeleton} {Y : Type*}

def empty (X : TangleSkeleton) (Y : Type*) : JacobiDiagram X Y :=
  ⟨∅, id, fun _ => rfl, fun _ => by simp only [id_eq, Finset.notMem_empty, not_false_eq_true],
    fun _ _ _ h => by simp only [Finset.notMem_empty] at h⟩

def loopDegree (D : JacobiDiagram X Y) : ℤ :=
  (((D.ends.filter (·.isInner)).card / 3 : ℕ) - ((D.ends.filter (!·.isInner)).card : ℤ)) / 2

def HalfEdge.legLabel : HalfEdge X Y → Option Y
  | .leg y _ => some y
  | _ => none

def HalfEdge.mapLeg (σ : Equiv.Perm Y) : Equiv.Perm (HalfEdge X Y) where
  toFun := fun | .leg y n => .leg (σ y) n | e => e
  invFun := fun | .leg y n => .leg (σ.symm y) n | e => e
  left_inv e := by cases e <;> simp only [Equiv.symm_apply_apply]
  right_inv e := by cases e <;> simp only [Equiv.apply_symm_apply]

def IsFullyMarked {m : ℕ} (D : JacobiDiagram (.twist 0) (Fin m)) : Prop :=
  D.IsBoundaryConnected ∧ ∀ i, (D.ends.filter (·.legLabel = some i)).card = 1

@[simp] theorem HalfEdge.mapLeg_inner (σ : Equiv.Perm Y) (v : ℕ) (k : Fin 3) :
    HalfEdge.mapLeg (X := X) σ (.inner v k) = .inner v k := rfl

@[simp] theorem HalfEdge.mapLeg_symm_inner (σ : Equiv.Perm Y) (v : ℕ) (k : Fin 3) :
    (HalfEdge.mapLeg (X := X) σ).symm (.inner v k) = .inner v k := rfl

def relabel (σ : Equiv.Perm Y) (D : JacobiDiagram X Y) : JacobiDiagram X Y where
  ends := D.ends.map (HalfEdge.mapLeg σ).toEmbedding
  pair e := HalfEdge.mapLeg σ (D.pair ((HalfEdge.mapLeg σ).symm e))
  pair_pair e := by
    simp only [Equiv.symm_apply_apply, D.pair_pair, Equiv.apply_symm_apply]
  pair_eq_self e := by
    rw [Finset.mem_map_equiv, ← D.pair_eq_self, ← Equiv.eq_symm_apply]
  inner_mem v k k' h := by
    rw [Finset.mem_map_equiv, HalfEdge.mapLeg_symm_inner] at h ⊢
    exact D.inner_mem v k k' h

end JacobiDiagram

namespace JacobiSpace

variable (R : Type*) [CommRing R] (X : TangleSkeleton) (Y : Type*)

def connectedPart : Submodule R (JacobiSpace R X Y) :=
  Submodule.span R ((fun D => Submodule.Quotient.mk (.single D 1)) '' {D | D.IsConnected})

def fullyMarkedPart (m : ℕ) : Submodule R (JacobiSpace R (.twist 0) (Fin m)) :=
  Submodule.span R ((fun D => Submodule.Quotient.mk (.single D 1)) '' {D | D.IsFullyMarked})

open JacobiDiagram (HalfEdge IsRelabel) in
def relabel (m : ℕ) (π : Equiv.Perm (Fin m)) :
    JacobiSpace R (.twist 0) (Fin m) →ₗ[R] JacobiSpace R (.twist 0) (Fin m) :=
  Submodule.mapQ _ _ (Finsupp.lmapDomain R R (JacobiDiagram.relabel π)) <|
    Submodule.span_le.2 fun r (hr : JacobiDiagram.Relator R true r) => Submodule.subset_span <| by
      classical
      change JacobiDiagram.Relator R true (r.mapDomain (JacobiDiagram.relabel π))
      obtain ⟨ρ, hρ⟩ : ∃ ρ : Equiv.Perm (Fin m), ∀ y n,
          HalfEdge.mapLeg (X := .twist 0) π (.leg y n) = .leg (ρ y) n := by
        obtain ⟨f, hf⟩ : ∃ f : Fin m → Fin m, ∀ y n,
            HalfEdge.mapLeg (X := .twist 0) π (.leg y n) = .leg (f y) n := ⟨_, fun _ _ => rfl⟩
        obtain ⟨g, hg⟩ : ∃ g : Fin m → Fin m, ∀ y n,
            (HalfEdge.mapLeg (X := .twist 0) π).symm (.leg y n) = .leg (g y) n :=
          ⟨_, fun _ _ => rfl⟩
        have hfg (y : Fin m) : f (g y) = y := by
          have h := (HalfEdge.mapLeg (X := .twist 0) π).apply_symm_apply (.leg y 0)
          rw [hg, hf] at h
          exact (HalfEdge.leg.inj h).1
        have hgf (y : Fin m) : g (f y) = y := by
          have h := (HalfEdge.mapLeg (X := .twist 0) π).symm_apply_apply (.leg y 0)
          rw [hf, hg] at h
          exact (HalfEdge.leg.inj h).1
        exact ⟨⟨f, g, hgf, hfg⟩, hf⟩
      have hρ' (y : Fin m) (n : ℕ) : (HalfEdge.mapLeg (X := .twist 0) π).symm (.leg y n) =
          .leg (ρ.symm y) n :=
        (Equiv.symm_apply_eq _).2 (by rw [hρ, ρ.apply_symm_apply])
      have hconj {τ : Equiv.Perm (HalfEdge (.twist 0) (Fin m))}
          {D D' : JacobiDiagram (.twist 0) (Fin m)} (h : IsRelabel τ D D') :
          IsRelabel (HalfEdge.mapLeg π * τ * (HalfEdge.mapLeg π)⁻¹) (D.relabel π)
            (D'.relabel π) := fun e => by
        simp only [JacobiDiagram.relabel, Equiv.Perm.mul_apply, Equiv.Perm.inv_def,
          Equiv.symm_apply_apply]
        rw [h]
      have hmul (a b : Equiv.Perm (HalfEdge (.twist 0) (Fin m))) :
          HalfEdge.mapLeg π * (a * b) * (HalfEdge.mapLeg π)⁻¹ =
            HalfEdge.mapLeg π * a * (HalfEdge.mapLeg π)⁻¹ *
              (HalfEdge.mapLeg π * b * (HalfEdge.mapLeg π)⁻¹) := by
        group
      have hswap : ∀ {_ : DecidableEq (HalfEdge (.twist 0) (Fin m))} (v w : ℕ) (k k' : Fin 3),
          HalfEdge.mapLeg (X := .twist 0) π * Equiv.swap (.inner v k) (.inner w k') *
            (HalfEdge.mapLeg π)⁻¹ = Equiv.swap (.inner v k) (.inner w k') := by
        intro _ v w k k'
        rw [← Equiv.swap_apply_apply]; rfl
      cases hr with
      | iso h =>
        rw [Finsupp.mapDomain_sub, Finsupp.mapDomain_single, Finsupp.mapDomain_single]
        obtain ⟨τ, hτ, hv, hl, φ, -, -, -⟩ := h
        refine .iso ⟨_, hconj hτ, fun v => ?_, fun y n => ?_, φ,
          fun j => j.elim (fun i => i.elim0) (fun i => i.elim0),
          fun a => a.elim0, fun j => j.elim (fun i => i.elim0) (fun i => i.elim0)⟩
        · obtain ⟨w, r, hw⟩ := hv v
          exact ⟨w, r, fun k => by
            simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, HalfEdge.mapLeg_symm_inner, hw,
              HalfEdge.mapLeg_inner]⟩
        · obtain ⟨k, hk⟩ := hl (ρ.symm y) n
          exact ⟨k, by
            simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, hρ', hk, hρ,
              ρ.apply_symm_apply]⟩
      | as _ h =>
        rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.mapDomain_single]
        obtain ⟨v, hv, hrel⟩ := h
        refine .as rfl ⟨v, Finset.mem_map_equiv.2 hv, ?_⟩
        have := hconj hrel
        rwa [hswap] at this
      | ihx _ h =>
        rw [Finsupp.mapDomain_add, Finsupp.mapDomain_add, Finsupp.mapDomain_single,
          Finsupp.mapDomain_single, Finsupp.mapDomain_single]
        obtain ⟨u, w, huw, hp, h₁, h₂⟩ := h
        have h₁' := hconj h₁
        have h₂' := hconj h₂
        rw [hmul, hswap, hswap] at h₁' h₂'
        refine .ihx rfl ⟨u, w, huw, ?_, h₁', h₂'⟩
        simp only [JacobiDiagram.relabel, HalfEdge.mapLeg_symm_inner, hp, HalfEdge.mapLeg_inner]
      | stu h =>
        obtain ⟨v, j, -⟩ := h
        exact j.elim (fun i => i.elim0) (fun i => i.elim0)

open JacobiDiagram (HalfEdge) in
def fullyMarkedAction (m : ℕ) (σ : Equiv.Perm (Fin m)) :
    fullyMarkedPart R m →ₗ[R] fullyMarkedPart R m :=
  (relabel R m σ⁻¹).restrict fun x hx => by
    suffices key : ∀ π, ∀ x ∈ fullyMarkedPart R m, relabel R m π x ∈ fullyMarkedPart R m from
      key _ x hx
    intro π x hx
    obtain ⟨ρ, hρ⟩ : ∃ ρ : Equiv.Perm (Fin m), ∀ y n,
        HalfEdge.mapLeg (X := .twist 0) π (.leg y n) = .leg (ρ y) n := by
      obtain ⟨f, hf⟩ : ∃ f : Fin m → Fin m, ∀ y n,
          HalfEdge.mapLeg (X := .twist 0) π (.leg y n) = .leg (f y) n := ⟨_, fun _ _ => rfl⟩
      obtain ⟨g, hg⟩ : ∃ g : Fin m → Fin m, ∀ y n,
          (HalfEdge.mapLeg (X := .twist 0) π).symm (.leg y n) = .leg (g y) n :=
        ⟨_, fun _ _ => rfl⟩
      have hfg (y : Fin m) : f (g y) = y := by
        have h := (HalfEdge.mapLeg (X := .twist 0) π).apply_symm_apply (.leg y 0)
        rw [hg, hf] at h
        exact (HalfEdge.leg.inj h).1
      have hgf (y : Fin m) : g (f y) = y := by
        have h := (HalfEdge.mapLeg (X := .twist 0) π).symm_apply_apply (.leg y 0)
        rw [hf, hg] at h
        exact (HalfEdge.leg.inj h).1
      exact ⟨⟨f, g, hgf, hfg⟩, hf⟩
    have hlab (e : HalfEdge (.twist 0) (Fin m)) :
        (HalfEdge.mapLeg π e).legLabel = e.legLabel.map ρ := by
      rcases e with _ | ⟨y, n⟩ | _
      · rfl
      · rw [hρ]; rfl
      · rfl
    have hfm (D : JacobiDiagram (.twist 0) (Fin m)) (hD : D.IsFullyMarked) :
        (D.relabel π).IsFullyMarked := by
      refine ⟨fun e he => ?_, fun i => ?_⟩
      · obtain ⟨e', he', hpath⟩ := hD.1 _ (Finset.mem_map_equiv.1 he)
        refine ⟨HalfEdge.mapLeg π e', by rcases e' with _ | _ | _ <;> exact he', ?_⟩
        have key : ∀ a b : HalfEdge (.twist 0) (Fin m),
            (b = D.pair a ∨ ∃ v k k', a = .inner v k ∧ b = .inner v k') →
            (HalfEdge.mapLeg π b = (D.relabel π).pair (HalfEdge.mapLeg π a) ∨
              ∃ v k k', HalfEdge.mapLeg π a = .inner v k ∧
                HalfEdge.mapLeg π b = .inner v k') := by
          rintro a b (rfl | ⟨v, k, k', rfl, rfl⟩)
          · exact Or.inl (by simp only [JacobiDiagram.relabel, Equiv.symm_apply_apply])
          · exact Or.inr ⟨v, k, k', rfl, rfl⟩
        have := Relation.ReflTransGen.lift (p := fun a b => b = (D.relabel π).pair a ∨
          ∃ v k k', a = HalfEdge.inner v k ∧ b = .inner v k') (HalfEdge.mapLeg π) key _ _ hpath
        rw [Function.onFun, Equiv.apply_symm_apply] at this
        exact this
      · have hcard : ((D.relabel π).ends.filter (·.legLabel = some i)).card =
            (D.ends.filter (·.legLabel = some (ρ.symm i))).card := by
          rw [show (D.relabel π).ends = D.ends.map (HalfEdge.mapLeg π).toEmbedding from rfl,
            Finset.filter_map, Finset.card_map]
          congr 1
          refine Finset.filter_congr fun e _ => ?_
          simp only [Function.comp_apply, Equiv.coe_toEmbedding, hlab]
          rcases e.legLabel with _ | y
          · simp only [Option.map_none, reduceCtorEq]
          · simp only [Option.map_some, Option.some.injEq, Equiv.eq_symm_apply]
        rw [hcard]
        exact hD.2 _
    refine (Submodule.span_le (p := (fullyMarkedPart R m).comap (relabel R m π))).2 ?_ hx
    rintro _ ⟨D, hD, rfl⟩
    refine Submodule.subset_span ⟨D.relabel π, hfm D hD, ?_⟩
    change _ = relabel R m π (Submodule.Quotient.mk _)
    rw [relabel, Submodule.mapQ_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

open JacobiDiagram (HalfEdge IsRelabel) in
def fullyMarkedRepresentation (m : ℕ) :
    Representation R (Equiv.Perm (Fin m))ᵐᵒᵖ (fullyMarkedPart R m) where
  toFun σ := fullyMarkedAction R m σ.unop
  map_one' := by
    have hmk (π : Equiv.Perm (Fin m)) (D : JacobiDiagram (.twist 0) (Fin m)) (r : R) :
        relabel R m π (Submodule.Quotient.mk (.single D r)) =
          Submodule.Quotient.mk (.single (D.relabel π) r) := by
      rw [relabel, Submodule.mapQ_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    have hD (D : JacobiDiagram (.twist 0) (Fin m)) : D.relabel 1 = D := by
      have h1 : HalfEdge.mapLeg (X := .twist 0) (1 : Equiv.Perm (Fin m)) = 1 :=
        Equiv.ext fun e => by cases e <;> rfl
      have hp : (D.relabel 1).pair = D.pair := funext fun e => by
        change HalfEdge.mapLeg 1 (D.pair ((HalfEdge.mapLeg 1).symm e)) = D.pair e
        rw [h1]; rfl
      exact JacobiDiagram.ext (Finset.ext fun e => by
        rw [← not_iff_not, ← (D.relabel 1).pair_eq_self, ← D.pair_eq_self, hp]) hp
    have hone : relabel R m 1 = LinearMap.id :=
      Submodule.linearMap_qext _ (Finsupp.lhom_ext fun D r => by
        simp only [LinearMap.comp_apply, Submodule.mkQ_apply, hmk, hD, LinearMap.id_apply])
    exact LinearMap.ext fun x => Subtype.ext (by
      simp only [fullyMarkedAction, MulOpposite.unop_one, inv_one, LinearMap.restrict_apply,
        hone, LinearMap.id_apply, Module.End.one_apply])
  map_mul' σ τ := by
    have hmk (π : Equiv.Perm (Fin m)) (D : JacobiDiagram (.twist 0) (Fin m)) (r : R) :
        relabel R m π (Submodule.Quotient.mk (.single D r)) =
          Submodule.Quotient.mk (.single (D.relabel π) r) := by
      rw [relabel, Submodule.mapQ_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    have hD (π ρ : Equiv.Perm (Fin m)) (D : JacobiDiagram (.twist 0) (Fin m)) :
        D.relabel (π * ρ) = (D.relabel ρ).relabel π := by
      have h2 : HalfEdge.mapLeg (X := .twist 0) (π * ρ) =
          HalfEdge.mapLeg π * HalfEdge.mapLeg ρ :=
        Equiv.ext fun e => by cases e <;> rfl
      have hp : (D.relabel (π * ρ)).pair = ((D.relabel ρ).relabel π).pair := funext fun e => by
        change HalfEdge.mapLeg (π * ρ) (D.pair ((HalfEdge.mapLeg (π * ρ)).symm e)) =
          HalfEdge.mapLeg π (HalfEdge.mapLeg ρ
            (D.pair ((HalfEdge.mapLeg ρ).symm ((HalfEdge.mapLeg π).symm e))))
        rw [h2]; rfl
      exact JacobiDiagram.ext (Finset.ext fun e => by
        rw [← not_iff_not, ← (D.relabel (π * ρ)).pair_eq_self,
          ← ((D.relabel ρ).relabel π).pair_eq_self, hp]) hp
    have hmul (π ρ : Equiv.Perm (Fin m)) :
        relabel R m (π * ρ) = relabel R m π ∘ₗ relabel R m ρ :=
      Submodule.linearMap_qext _ (Finsupp.lhom_ext fun D r => by
        simp only [LinearMap.comp_apply, Submodule.mkQ_apply, hmk, hD])
    refine LinearMap.ext fun x => Subtype.ext ?_
    simp only [fullyMarkedAction, MulOpposite.unop_mul, mul_inv_rev, hmul]
    rfl

end JacobiSpace

def JacobiAlgebra.completedSpan (R : Type*) [CommRing R] (L : Type*)
    (S : Set (JacobiDiagram (.twist 0) L)) : Submodule R (JacobiAlgebra.Completion R L) :=
  ⨅ n : ℕ, ((Submodule.span R ((fun D => RingQuot.mkAlgHom R (JacobiDiagram.AlgRel R L)
    (FreeAlgebra.ι R D)) '' S)).map (Ideal.Quotient.mkₐ R (degreeIdeal R L n)).toLinearMap).comap
      ((Pi.evalAlgHom R (fun n => JacobiAlgebra R L ⧸ degreeIdeal R L n) n).comp
        (completionSubalgebra R L).val).toLinearMap

namespace OpenJacobiAlgebra

variable (R : Type*) [CommRing R]

def connectedPart : Submodule R (OpenJacobiAlgebra R) :=
  JacobiAlgebra.completedSpan R Unit {D | D.IsConnected}

def loopPart (l : ℤ) : Submodule R (OpenJacobiAlgebra R) :=
  JacobiAlgebra.completedSpan R Unit {D | D.IsConnected ∧ D.loopDegree = l}

end OpenJacobiAlgebra

def RatFunc.invert (K : Type*) [Field K] : RatFunc K →ₐ[K] RatFunc K :=
  RatFunc.liftAlgHom (Polynomial.aeval (RatFunc.X⁻¹ : RatFunc K)) fun p hp => by
    have h : Transcendental K (RatFunc.X⁻¹ : RatFunc K) := fun h =>
      RatFunc.transcendental_X (IsAlgebraic.inv_iff.mp h)
    exact mem_nonZeroDivisors_of_ne_zero fun h0 => nonZeroDivisors.ne_zero hp
      (transcendental_iff_injective.mp h (h0.trans (map_zero _).symm))

def RatFunc.laurentAdjoinInv (A : RatFunc ℚ) : Subring (RatFunc ℚ) :=
  (Algebra.adjoin ℚ {RatFunc.X, RatFunc.X⁻¹, A⁻¹}).toSubring

structure RatLabeledJacobiDiagram (R : Type*) [Field R] (S : Subring (RatFunc R)) where
  toJacobiDiagram : JacobiDiagram (.twist 0) Empty
  label : JacobiDiagram.HalfEdge (.twist 0) Empty → RatFunc R
  label_mem : ∀ e ∈ toJacobiDiagram.ends, label e ∈ S
  label_pair : ∀ e ∈ toJacobiDiagram.ends,
    label (toJacobiDiagram.pair e) = RatFunc.invert R (label e)

namespace RatLabeledJacobiDiagram

variable {R : Type*} [Field R] {S : Subring (RatFunc R)}

def IsRelabel (σ : Equiv.Perm (JacobiDiagram.HalfEdge (.twist 0) Empty))
    (D D' : RatLabeledJacobiDiagram R S) : Prop :=
  JacobiDiagram.IsRelabel σ D.1 D'.1 ∧ ∀ e ∈ D.1.ends, D'.label (σ e) = D.label e

def AgreeOff (h : JacobiDiagram.HalfEdge (.twist 0) Empty) (D D' : RatLabeledJacobiDiagram R S) :
    Prop :=
  D.1 = D'.1 ∧ h ∈ D.1.ends ∧ ∀ e ∈ D.1.ends, e ≠ h → e ≠ D.1.pair h → D'.label e = D.label e

open Classical in
inductive Relator : (RatLabeledJacobiDiagram R S →₀ R) → Prop
  | iso {D D' σ} : IsRelabel σ D D' → (∀ v, ∃ w r, ∀ k, σ (.inner v k) = .inner w (k + r)) →
      Relator (.single D 1 - .single D' 1)
  | as {D D' v} : .inner v 0 ∈ D.1.ends → IsRelabel (Equiv.swap (.inner v 1) (.inner v 2)) D D' →
      Relator (.single D 1 + .single D' 1)
  | ihx {D₁ D₂ D₃ u w} : u ≠ w → D₁.1.pair (.inner u 0) = .inner w 0 → D₁.label (.inner u 0) = 1 →
      IsRelabel (Equiv.swap (.inner u 1) (.inner u 2) * Equiv.swap (.inner u 2) (.inner w 1))
        D₁ D₂ →
      IsRelabel (Equiv.swap (.inner u 1) (.inner u 2) * Equiv.swap (.inner u 2) (.inner w 1))
        D₂ D₃ → Relator (.single D₁ 1 + .single D₂ 1 + .single D₃ 1)
  | add {D D' D'' h} : AgreeOff h D D'' → AgreeOff h D' D'' →
      D''.label h = D.label h + D'.label h → Relator (.single D'' 1 - .single D 1 - .single D' 1)
  | smul {D D' h} (r : R) : AgreeOff h D D' → D'.label h = algebraMap R _ r * D.label h →
      Relator (.single D' 1 - r • .single D 1)
  | push {D D' v} : .inner v 0 ∈ D.1.ends → D.1 = D'.1 → (∀ e ∈ D.1.ends, D'.label e =
      RatFunc.X ^ ((if ∃ k, e = .inner v k then 1 else 0) -
        (if ∃ k, D.1.pair e = .inner v k then 1 else 0) : ℤ) * D.label e) →
      Relator (.single D 1 - .single D' 1)

end RatLabeledJacobiDiagram

abbrev LabeledJacobiSpace (R : Type*) [Field R] (S : Subring (RatFunc R)) : Type _ :=
  (RatLabeledJacobiDiagram R S →₀ R) ⧸
    Submodule.span R {r : RatLabeledJacobiDiagram R S →₀ R | RatLabeledJacobiDiagram.Relator r}

namespace ComplementaryLemmas

open Jacobi in
/-- The series of open Jacobi diagrams that a marked graph stands for: every edge `e`, marked by
the series `f_e = ∑ c_{e,m} x ^ m`, is replaced by the sum over `m` of `c_{e,m}` times the edge
with `m` legs attached on the side of the mark, on all edges at once and multilinearly.  This is
`Jacobi.MarkedOpenDiagram.expand` in the algebra of all open diagrams, so that the graphs with a
component without legs are kept.  It is meant for graphs without circles. -/
def fullExpand (M : MarkedOpenDiagram ℚ) : FullOpenSpace.Completed ℚ :=
  ⟨PowerSeries.mk fun d => ∑ n ∈ (Fintype.piFinset fun _ : M.E => Finset.range (d + 1)) with
      Fintype.card M.V + 2 * ∑ e, n e = 2 * d,
      (∏ e, PowerSeries.coeff (n e) (M.series e)) • FullOpenSpace.cls ℚ (M.attachGraph n),
    fun d => by
      rw [PowerSeries.coeff_mk]
      refine Submodule.sum_mem _ fun n hn => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨_, _, _, ?_, rfl⟩)
      rw [Fintype.card_sum, Fintype.card_sigma]
      simp only [Fintype.card_fin]
      have := (Finset.mem_filter.1 hn).2
      omega⟩

/-- The marked graph `M` is the labelled Jacobi diagram `D` with every label `f(t)` expanded at
`t = e ^ h`.  The vertices of `M` are those of `D`, with the same half-edges in the same cyclic
order.  Every edge of `M` runs from its end `0` to its end `1`, and its mark is the power series
`f(e ^ h)` for the label `f(t)` that the edge of `D` has in this direction. -/
def IsExpansion {S : Subring (RatFunc ℚ)} (D : RatLabeledJacobiDiagram ℚ S)
    (M : Jacobi.MarkedOpenDiagram ℚ) : Prop :=
  ∃ φ : M.V ≃ {v : ℕ // JacobiDiagram.HalfEdge.inner v 0 ∈ D.1.ends}, ∀ e, ∃ v i w j,
    M.glue (.inr (e, 0)) = .inl (v, i) ∧ M.glue (.inr (e, 1)) = .inl (w, j) ∧
      D.1.pair (.inner (φ v) i) = .inner (φ w) j ∧
      M.series e * Polynomial.aeval (PowerSeries.exp ℚ) (D.label (.inner (φ v) i)).denom =
        Polynomial.aeval (PowerSeries.exp ℚ) (D.label (.inner (φ v) i)).num

end ComplementaryLemmas

end
