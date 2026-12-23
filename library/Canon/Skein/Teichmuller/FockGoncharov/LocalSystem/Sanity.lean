import Canon.Skein.Teichmuller.FockGoncharov.LocalSystem
import Canon.Skein.Teichmuller.FockGoncharov.LocalSystem.GLocalSystem.Sanity
import Mathlib.Topology.FiberBundle.Constructions
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Instances.AddCircle.Defs
import Canon.Topology.FiberBundle.Associated
import Canon.Skein.Teichmuller.FockGoncharov.Surface
import Canon.Skein.Teichmuller.FockGoncharov.Surface.Sanity
import Canon.Lemmas.Topology.FiberBundle.PrincipalBundle
import Canon.Geometry.Manifold.PuncturedBoundary
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

open Bundle MulOpposite CategoryTheory
open scoped commutatorElement

noncomputable section

namespace GLocalSystem.Sanity

variable {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G]

variable {X : Type} [TopologicalSpace X]

/-- For `U ≤ B`, the continuous map `L/U → L/B`, `[p] ↦ [p]`, lies over `X` and sends every
decoration (flat section of `L/U`) to a framing (flat section of `L/B`): `A_{G,Ŝ} → X_{G,Ŝ}`.
Catalogue: qt-def-decorated-local-system. -/
theorem exists_framing_of_decoration (L : GLocalSystem G X) {U B : Subgroup G} (hUB : U ≤ B)
    (Y : Set X) :
    ∃ φ : L.quotientBundle U → L.quotientBundle B, Continuous φ ∧
      (∀ p, φ (Quotient.mk _ p) = Quotient.mk _ p) ∧
      (∀ z, quotientBundle.proj L B (φ z) = quotientBundle.proj L U z) ∧
      ∀ α : L.FlatSection U Y, ∃ β : L.FlatSection B Y, β.1 = φ ∘ α.1 := by
  have hr : ∀ a b : L.E, MulAction.orbitRel U.op L.E a b → MulAction.orbitRel B.op L.E a b :=
    fun _ _ ⟨m, hm⟩ => ⟨⟨m.1, hUB m.2⟩, hm⟩
  let φ : L.quotientBundle U → L.quotientBundle B := Quotient.map' id hr
  have hφ : Continuous φ := continuous_id.quotient_map' hr
  have hproj : ∀ z, quotientBundle.proj L B (φ z) = quotientBundle.proj L U z := fun z =>
    Quotient.inductionOn z fun _ => rfl
  exact ⟨φ, hφ, fun _ => rfl, hproj, fun α =>
    ⟨⟨φ ∘ α.1, hφ.comp α.2.1, fun y => (hproj _).trans (α.2.2 y)⟩, rfl⟩⟩

/-- The fibre of `L_P` of the trivial local system is `G ⧸ P`: `[x, g] = [x, g']` iff `g⁻¹ g' ∈ P`.
Catalogue: qt-def-associated-flag-bundle-l-b-and-principal-affine-bundle-l-a. -/
theorem quotientBundle_mk_eq_iff (P : Subgroup G) (x : X) (g g' : G) :
    (Quotient.mk _ ⟨x, g⟩ : (trivialBundle G X).quotientBundle P) = Quotient.mk _ ⟨x, g'⟩ ↔
      g⁻¹ * g' ∈ P := by
  rw [Quotient.eq]
  constructor
  · rintro ⟨m, hm⟩
    have h2 : g' * (m : Gᵐᵒᵖ).unop = g :=
      congrArg (fun p : TotalSpace G (Trivial X G) => (p.2 : G)) hm
    rw [← h2]
    simpa using P.inv_mem m.2
  · intro h
    refine ⟨⟨op (g'⁻¹ * g), show g'⁻¹ * g ∈ P by simpa using P.inv_mem h⟩, ?_⟩
    show (⟨x, g' * (g'⁻¹ * g)⟩ : TotalSpace G (Trivial X G)) = ⟨x, g⟩
    rw [mul_inv_cancel_left]

/-- For `P = G` the bundle `L/G` is the base: its projection to `X` is injective.
Catalogue: qt-def-associated-flag-bundle-l-b-and-principal-affine-bundle-l-a. -/
theorem quotientBundle_proj_injective_top :
    Function.Injective (quotientBundle.proj (trivialBundle G X) ⊤) := by
  intro a b h
  induction a using Quotient.inductionOn with | h p => ?_
  induction b using Quotient.inductionOn with | h q => ?_
  obtain ⟨x, g⟩ := p
  obtain ⟨y, g'⟩ := q
  change x = y at h
  subst h
  exact (quotientBundle_mk_eq_iff ⊤ x g g').2 (Subgroup.mem_top _)

/-- Flatness: two flat sections of `L/⊥ = L` of the trivial local system over a connected space
that agree at one point agree everywhere (parallel transport is unique).
Catalogue: qt-def-framed-g-local-system-on-a-marked-surface-via-a-flat-section. -/
theorem flatSection_eq_of_eq [PreconnectedSpace X]
    (β β' : (trivialBundle G X).FlatSection ⊥ Set.univ) (y₀ : (Set.univ : Set X))
    (h₀ : β.1 y₀ = β'.1 y₀) : β = β' := by
  have hsnd : Continuous fun p : TotalSpace G (Trivial X G) => (p.2 : G) :=
    (continuous_snd.comp (Trivial.homeomorphProd X G).continuous).congr fun _ => rfl
  let φ : (trivialBundle G X).quotientBundle ⊥ → G :=
    Quotient.lift (fun p : TotalSpace G (Trivial X G) => (p.2 : G)) (by
      intro a b h
      obtain ⟨m, rfl⟩ := h
      show b.2 * (m : Gᵐᵒᵖ).unop = b.2
      rw [Subgroup.mem_bot.1 (m.2 : (m : Gᵐᵒᵖ).unop ∈ (⊥ : Subgroup G)), mul_one])
  have hφ : Continuous φ := hsnd.quotient_lift _
  have hX : PreconnectedSpace (Set.univ : Set X) := Subtype.preconnectedSpace isPreconnected_univ
  refine Subtype.ext (funext fun y => ?_)
  have hc : φ (β.1 y) = φ (β'.1 y) :=
    (hX.constant (hφ.comp β.2.1) (x := y) (y := y₀)).trans
      ((congrArg _ h₀).trans (hX.constant (hφ.comp β'.2.1) (x := y₀) (y := y)))
  have h1 := β.2.2 y
  have h2 := β'.2.2 y
  obtain ⟨p, hp⟩ := Quotient.exists_rep (β.1 y)
  obtain ⟨q, hq⟩ := Quotient.exists_rep (β'.1 y)
  rw [← hp] at h1 hc ⊢
  rw [← hq] at h2 hc ⊢
  obtain ⟨x, g⟩ := p
  obtain ⟨x', g'⟩ := q
  change x = (y : X) at h1
  change x' = (y : X) at h2
  change g = g' at hc
  subst h1 h2 hc
  rfl

/-- The fibre coordinate `L/P → G ⧸ P` of the trivial local system, `[x, g] ↦ g P`. -/
def fibreClass (P : Subgroup G) : (trivialBundle G X).quotientBundle P → G ⧸ P :=
  Quotient.lift (fun p : TotalSpace G (Trivial X G) => ((p.2 : G) : G ⧸ P)) (by
    rintro a b ⟨m, rfl⟩
    show ((b.2 * (m : Gᵐᵒᵖ).unop : G) : G ⧸ P) = ((b.2 : G) : G ⧸ P)
    rw [QuotientGroup.eq, mul_inv_rev, inv_mul_cancel_right]
    exact P.inv_mem m.2)

/-- Case (ii) (arcs): on the trivial local system over a preconnected base, evaluation at a
point is a bijection from the flat sections of `L/P` to `G ⧸ P`; each is the constant section.
Catalogue: qt-def-framed-g-local-system-on-a-marked-surface-via-a-flat-section. -/
theorem flatSection_eval_bijective [PreconnectedSpace X] (P : Subgroup G)
    (y₀ : (Set.univ : Set X)) :
    Function.Bijective
      fun β : (trivialBundle G X).FlatSection P Set.univ => fibreClass P (β.1 y₀) := by
  have hsnd : Continuous fun p : TotalSpace G (Trivial X G) => (p.2 : G) :=
    (continuous_snd.comp (Trivial.homeomorphProd X G).continuous).congr fun _ => rfl
  have hφ : Continuous (fibreClass (X := X) P) := by
    refine Continuous.quotient_lift ?_ _
    exact (continuous_of_discreteTopology (f := (QuotientGroup.mk : G → G ⧸ P))).comp hsnd
  have : DiscreteTopology (G ⧸ P) := QuotientGroup.discreteTopology (isOpen_discrete _)
  have hX : PreconnectedSpace (Set.univ : Set X) := Subtype.preconnectedSpace isPreconnected_univ
  have key : ∀ z z' : (trivialBundle G X).quotientBundle P,
      quotientBundle.proj _ P z = quotientBundle.proj _ P z' →
        fibreClass P z = fibreClass P z' → z = z' := by
    intro z z'
    induction z using Quotient.inductionOn with | h p => ?_
    induction z' using Quotient.inductionOn with | h q => ?_
    obtain ⟨x, g⟩ := p
    obtain ⟨x', g'⟩ := q
    intro h1 h2
    change x = x' at h1
    subst h1
    exact (quotientBundle_mk_eq_iff P x g g').2 (QuotientGroup.eq.1 h2)
  constructor
  · intro β β' h
    refine Subtype.ext (funext fun y => key _ _ ((β.2.2 y).trans (β'.2.2 y).symm) ?_)
    exact (hX.constant (hφ.comp β.2.1) (x := y) (y := y₀)).trans
      (h.trans (hX.constant (hφ.comp β'.2.1) (x := y₀) (y := y)))
  · intro q
    induction q using QuotientGroup.induction_on with | H g => ?_
    refine ⟨⟨fun y => Quotient.mk _ ⟨(y : X), g⟩, continuous_quotient_mk'.comp
      (((Trivial.homeomorphProd X G).symm.continuous.comp
        (continuous_subtype_val.prodMk continuous_const)).congr fun _ => rfl), fun _ => rfl⟩, rfl⟩

/-- Degenerate case: over `Y = ∅` (empty punctured boundary) there is exactly one framing.
Catalogue: qt-def-framed-local-system. -/
theorem flatSection_empty_subsingleton (L : GLocalSystem G X) (P : Subgroup G) :
    Subsingleton (L.FlatSection P (∅ : Set X)) :=
  ⟨fun _ _ => Subtype.ext (funext fun y => absurd y.2 (Set.notMem_empty _))⟩

/-- Isomorphism of framed (decorated) local systems is symmetric (it needs `G`-equivariance).
Catalogue: qt-def-framed-local-system. -/
theorem flagged_iso_symm {P : Subgroup G} {Y : Set X} {F F' : Flagged G P Y} (h : F.Iso F') :
    F'.Iso F := by
  obtain ⟨f, hproj, hequiv, hflag⟩ := h
  have hequiv' : ∀ (g : Gᵐᵒᵖ) p, f.symm (g • p) = g • f.symm p := fun g p =>
    f.injective (by rw [hequiv, f.apply_symm_apply, f.apply_symm_apply])
  refine ⟨f.symm, fun p => ?_, hequiv', fun y p' hp' => ?_⟩
  · rw [← hproj (f.symm p), f.apply_symm_apply]
  · obtain ⟨p, hp⟩ := Quotient.exists_rep (F.flag.1 y)
    have h1 := hflag y p hp.symm
    rw [hp'] at h1
    obtain ⟨m, hm⟩ := Quotient.exact h1
    rw [← hp]
    apply Quotient.sound
    show ∃ m : P.op, m • f.symm p' = p
    refine ⟨m⁻¹, ?_⟩
    rw [← hm]
    change m⁻¹ • f.symm ((m : Gᵐᵒᵖ) • f p) = p
    rw [hequiv', f.symm_apply_apply]
    exact inv_smul_smul m p

end GLocalSystem.Sanity

namespace GLocalSystem.Sanity

variable {G : Type} [Group G]

/-- In the monodromic stack, `ρ ≅ σ` iff `σ = g ρ g⁻¹` for some `g`: isomorphism classes are
conjugacy classes of representations.
Catalogue: qt-def-monodromic-and-de-rham-algebraic-structures-on-the-moduli-st. -/
theorem monodromicStack_nonempty_hom_iff (X : Type) [TopologicalSpace X] (x : X)
    (ρ σ : FundamentalGroup.Concat X x →* G) :
    Nonempty ((ActionCategory.objEquiv (ConjAct G) _ ρ : monodromicStack G X x) ⟶
        ActionCategory.objEquiv (ConjAct G) _ σ) ↔
      ∃ g : G, ∀ γ, σ γ = g * ρ γ * g⁻¹ := by
  constructor
  · rintro ⟨⟨g, hg⟩⟩
    exact ⟨ConjAct.ofConjAct g, fun γ =>
      (congrArg (fun τ : FundamentalGroup.Concat X x →* G => τ γ) hg).symm⟩
  · rintro ⟨g, hg⟩
    exact ⟨⟨ConjAct.toConjAct g, MonoidHom.ext fun γ => (hg γ).symm⟩⟩

/-- The stabiliser of `ρ` is the centraliser of its image: `g • ρ = ρ` (`g : ConjAct G` acting by
conjugation) iff `g` commutes with `ρ`.
Catalogue: qt-def-monodromic-and-de-rham-algebraic-structures-on-the-moduli-st. -/
theorem representationSpace_smul_eq_self_iff {Γ : Type} [Group Γ] (ρ : Γ →* G)
    (g : ConjAct G) :
    g • ρ = ρ ↔ ∀ γ, ConjAct.ofConjAct g * ρ γ = ρ γ * ConjAct.ofConjAct g := by
  constructor
  · intro h γ
    have := DFunLike.congr_fun h γ
    change ConjAct.ofConjAct g * _ * (ConjAct.ofConjAct g)⁻¹ = _ at this
    rwa [mul_inv_eq_iff_eq_mul] at this
  · intro h
    exact MonoidHom.ext fun γ =>
      show ConjAct.ofConjAct g * _ * (ConjAct.ofConjAct g)⁻¹ = _ by rw [h γ, mul_inv_cancel_right]

end GLocalSystem.Sanity

namespace FramedRepresentation.Sanity

variable {G : Type} [Group G] (B : Subgroup G)

/-- On an annulus (`g = 0`, two holes) the relation (2.4) forces `X_{γ₂} = X_{γ₁}⁻¹`.
Catalogue: qt-def-framed-representation-of-1-s-x-into-g. -/
theorem annulus_gamma {J : Type} (hole : J → Option (Fin 2))
    (r : FramedRepresentation G B 0 2 hole) : r.γ 1 = (r.γ 0)⁻¹ := by
  have h := r.relation
  simp only [List.ofFn_zero, List.ofFn_succ, List.prod_nil, List.prod_cons, one_mul,
    mul_one, Fin.succ_zero_eq_one] at h
  exact eq_inv_of_mul_eq_one_right h

/-- On a closed torus (`g = 1`, no holes) the relation (2.4) forces `X_α X_β = X_β X_α`.
Catalogue: qt-def-framed-representation-of-1-s-x-into-g. -/
theorem torus_comm {J : Type} (hole : J → Option (Fin 0))
    (r : FramedRepresentation G B 1 0 hole) : r.α 0 * r.β 0 = r.β 0 * r.α 0 := by
  have h := r.relation
  simp only [List.ofFn_zero, List.ofFn_succ, List.prod_nil, List.prod_cons, mul_one] at h
  exact commutatorElement_eq_one_iff_mul_comm.1 h

/-- The disc with one marked arc, trivial monodromy and the standard flag `B`. -/
def trivialFramed : FramedRepresentation G B 0 0 (fun _ : Unit => none) :=
  ⟨Fin.elim0, Fin.elim0, Fin.elim0, fun _ => ((1 : G) : G ⧸ B), by simp,
    fun _ k => k.elim0⟩

/-- The automorphisms of the trivial framed representation in `X_{G,Ŝ}` are exactly `B`.
Catalogue: qt-con-the-moduli-stack-x-g-as-the-quotient-stack-of-framed-represe. -/
theorem smul_trivialFramed_iff (x : G) : x • trivialFramed B = trivialFramed B ↔ x ∈ B := by
  constructor
  · intro h
    have h' := congrArg (fun r => r.flag ()) h
    change x • ((1 : G) : G ⧸ B) = ((1 : G) : G ⧸ B) at h'
    rw [MulAction.Quotient.smul_mk, QuotientGroup.eq] at h'
    simpa using B.inv_mem h'
  · intro h
    refine FramedRepresentation.ext (funext fun i => i.elim0) (funext fun i => i.elim0)
      (funext fun i => i.elim0) (funext fun _ => ?_)
    show x • ((1 : G) : G ⧸ B) = ((1 : G) : G ⧸ B)
    rw [MulAction.Quotient.smul_mk, QuotientGroup.eq]
    simpa using B.inv_mem h

/-- Isomorphism classes of `X_{G,Ŝ}` are `G`-orbits: `r ≅ r'` in the stack iff `r' = x • r`.
Catalogue: qt-con-the-moduli-stack-x-g-as-the-quotient-stack-of-framed-represe. -/
theorem stack_nonempty_iso_iff {g n : ℕ} {J : Type} {hole : J → Option (Fin n)}
    (r r' : FramedRepresentation G B g n hole) :
    Nonempty ((ActionCategory.objEquiv G _ r : FramedRepresentation.stack G B g n hole) ≅
      ActionCategory.objEquiv G _ r') ↔ ∃ x : G, x • r = r' := by
  constructor
  · rintro ⟨e⟩
    exact ⟨e.hom.1, e.hom.2⟩
  · rintro ⟨x, hx⟩
    exact ⟨(Groupoid.isoEquivHom _ _).symm ⟨x, hx⟩⟩

/-- Degenerate case `π = 1`, `C = pt`: there is exactly one framing class (`G` moves any flag to
any other).
Catalogue: qt-con-the-framing-map-f-b-c-mod-g-c. -/
theorem framingClass_punit_subsingleton : Subsingleton (framingClass G B PUnit PUnit) := by
  constructor
  intro a b
  induction a using Quotient.inductionOn with | h p => ?_
  induction b using Quotient.inductionOn with | h q => ?_
  apply Quotient.sound
  obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (p.1.2 PUnit.unit)
  obtain ⟨b, hb⟩ := QuotientGroup.mk_surjective (q.1.2 PUnit.unit)
  refine ⟨a * b⁻¹, Subtype.ext (Prod.ext (MonoidHom.ext fun γ => ?_) (funext fun c => ?_))⟩
  · show a * b⁻¹ * q.1.1 γ * (a * b⁻¹)⁻¹ = p.1.1 γ
    rw [Subsingleton.elim γ 1, map_one, map_one]
    group
  · show (a * b⁻¹) • q.1.2 c = p.1.2 c
    rw [Subsingleton.elim c PUnit.unit, ← hb, ← ha, MulAction.Quotient.smul_mk, smul_eq_mul,
      inv_mul_cancel_right]

/-- Framing classes exist: the trivial representation with a constant flag.
Catalogue: qt-con-the-framing-map-f-b-c-mod-g-c. -/
theorem framingClass_nonempty (Γ C : Type) [Group Γ] [MulAction Γ C] :
    Nonempty (framingClass G B Γ C) :=
  ⟨Quotient.mk _ ⟨(1, fun _ => ((1 : G) : G ⧸ B)), fun γ c => by simp⟩⟩

end FramedRepresentation.Sanity

namespace FramedRepresentation.Sanity

/-- `GL₁ = (-)ˣ` as a functor `CommRingCat ⥤ GrpCat`. -/
def unitsFunctor : CommRingCat.{0} ⥤ GrpCat.{0} where
  obj R := GrpCat.of Rˣ
  map f := GrpCat.ofHom (Units.map (f.hom : _ →* _))
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

/-- Agreement for `G = GL₁`: the monodromy of `ρ : π → Rˣ` around `γ` is the class of the image
of `ρ(γ)` under Mathlib's `Units.map` of `R → Frac R` (not of its inverse).
Catalogue: qt-def-field-of-rational-functions-on-the-moduli-space-and-monodrom. -/
theorem universalMonodromy_units {R : CommRingCat.{0}} [IsDomain R] {Γ : Type} [Group Γ]
    (ρ : Γ →* (R : Type)ˣ) (γ : Γ) :
    universalMonodromy unitsFunctor (R := R) ρ γ =
      ConjClasses.mk (Units.map (algebraMap R (FractionRing R) : R →* FractionRing R) (ρ γ)) :=
  rfl

/-- The monodromy around the trivial loop is the trivial class.
Catalogue: qt-def-field-of-rational-functions-on-the-moduli-space-and-monodrom. -/
theorem universalMonodromy_one (𝒢 : CommRingCat.{0} ⥤ GrpCat.{0}) {R : CommRingCat.{0}}
    [IsDomain R] {Γ : Type} [Group Γ] (ρ : Γ →* 𝒢.obj R) : universalMonodromy 𝒢 ρ 1 = 1 := by
  simp only [universalMonodromy, map_one]
  rfl

/-- Characterisation: the monodromy is invariant under conjugating `ρ` by `h ∈ 𝒢(R)`, so it depends
only on the point of the moduli, not on the representative `ρ`.
Catalogue: qt-def-field-of-rational-functions-on-the-moduli-space-and-monodrom. -/
theorem universalMonodromy_conj (𝒢 : CommRingCat.{0} ⥤ GrpCat.{0}) {R : CommRingCat.{0}}
    [IsDomain R] {Γ : Type} [Group Γ] (ρ : Γ →* 𝒢.obj R) (h : 𝒢.obj R) (γ : Γ) :
    universalMonodromy 𝒢 ((MulAut.conj h).toMonoidHom.comp ρ) γ = universalMonodromy 𝒢 ρ γ := by
  simp only [universalMonodromy, MonoidHom.coe_comp, Function.comp_apply,
    MulEquiv.coe_toMonoidHom, MulAut.conj_apply, map_mul, map_inv]
  rw [ConjClasses.mk_eq_mk_iff_isConj]
  exact (isConj_iff.2 ⟨_, rfl⟩).symm

/-- The annulus representation `X_{γ₁} = t`, `X_{γ₂} = t⁻¹` in `ℤ = ⟨t⟩`, `B = G`, with
one boundary component, the unmarked hole `1` (`mark = some 0`) or marked (`none`). -/
def annulusRep (mark : Option (Fin 2)) :
    FramedRepresentation (Multiplicative ℤ) ⊤ 0 2 (fun _ : Unit => mark) :=
  ⟨Fin.elim0, Fin.elim0, ![Multiplicative.ofAdd 1, Multiplicative.ofAdd (-1)],
    fun _ => ((1 : Multiplicative ℤ) : Multiplicative ℤ ⧸ (⊤ : Subgroup _)), by decide,
    fun _ _ _ => @Subsingleton.elim _ QuotientGroup.subsingleton_quotient_top _ _⟩

/-- Test (`G = ℤ`, `B = G`, `U = 1`, so `H = ℤ`): `κ` at the unmarked hole is `X_{γ₁} = t`.
Catalogue: qt-con-projection-from-x-g-s-to-a-power-of-the-cartan-group. -/
theorem cartanProjection_annulus :
    (annulusRep (some 0)).cartanProjection ⊥ ⟨(), rfl⟩ =
      ConjClasses.mk (QuotientGroup.mk ⟨Multiplicative.ofAdd 1, Subgroup.mem_top _⟩) := by
  unfold cartanProjection
  congr 2
  apply Subtype.ext
  show _ * Multiplicative.ofAdd (1 : ℤ) * _ = _
  rw [mul_comm, mul_inv_cancel_left]

/-- `κ` is `G`-invariant, so it descends to `X_{G,S}`: `κ(x • r) = κ(r)`.
Catalogue: qt-con-projection-from-x-g-s-to-a-power-of-the-cartan-group. -/
theorem cartanProjection_smul {G : Type} [Group G] {B : Subgroup G} (U : Subgroup G)
    [(U.subgroupOf B).Normal] {g n : ℕ} {J : Type} {hole : J → Option (Fin n)} (x : G)
    (r : FramedRepresentation G B g n hole) (j : {j : J // (hole j).isSome}) :
    (x • r).cartanProjection U j = r.cartanProjection U j := by
  have key : ∀ (a a' : G) (ha : a ∈ B) (ha' : a' ∈ B) (c : G) (hc : c ∈ B), a' = c⁻¹ * a * c →
      ConjClasses.mk (QuotientGroup.mk ⟨a', ha'⟩ : B ⧸ U.subgroupOf B) =
        ConjClasses.mk (QuotientGroup.mk ⟨a, ha⟩) := by
    rintro a _ ha ha' c hc rfl
    rw [ConjClasses.mk_eq_mk_iff_isConj]
    refine isConj_iff.2 ⟨QuotientGroup.mk ⟨c, hc⟩, ?_⟩
    rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
    congr 1
    apply Subtype.ext
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    group
  have hb : ((((x • r).flag j).out : G) : G ⧸ B) = ((x * (r.flag j).out : G) : G ⧸ B) := by
    rw [QuotientGroup.out_eq']
    show x • r.flag j = _
    conv_lhs => rw [← QuotientGroup.out_eq' (r.flag j)]
    simp only [MulAction.Quotient.smul_mk, smul_eq_mul]
  have hc : (x * (r.flag j).out)⁻¹ * ((x • r).flag j).out ∈ B := QuotientGroup.eq.1 hb.symm
  refine key _ _ _ _ _ hc ?_
  show ((x • r).flag j).out⁻¹ * (x * r.γ ((hole j).get j.2) * x⁻¹) * ((x • r).flag j).out =
    ((x * (r.flag j).out)⁻¹ * ((x • r).flag j).out)⁻¹ *
      ((r.flag j).out⁻¹ * r.γ ((hole j).get j.2) * (r.flag j).out) *
        ((x * (r.flag j).out)⁻¹ * ((x • r).flag j).out)
  group

/-- Degenerate case `U = B` (`H = B/B` trivial): `κ = 1` for every framed representation.
Catalogue: qt-con-projection-from-x-g-s-to-a-power-of-the-cartan-group. -/
theorem cartanProjection_self {G : Type} [Group G] (B : Subgroup G) [(B.subgroupOf B).Normal]
    {g n : ℕ} {J : Type} {hole : J → Option (Fin n)} (r : FramedRepresentation G B g n hole)
    (j : {j : J // (hole j).isSome}) : r.cartanProjection B j = 1 := by
  show ConjClasses.mk _ = ConjClasses.mk 1
  congr 1
  rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
  exact SetLike.coe_mem _

/-- A framed representation whose monodromy around a (marked) hole is `t ≠ 1` in `ℤ` is not
unipotent.
Catalogue: qt-def-moduli-space-u-g-of-unipotent-framed-g-local-systems. -/
theorem annulusRep_not_isUnipotent : ¬ (annulusRep none).IsUnipotent ⊥ := by
  rintro ⟨h, -⟩
  obtain ⟨x, hx⟩ := h 0
  rw [Subgroup.mem_bot] at hx
  change x⁻¹ * Multiplicative.ofAdd (1 : ℤ) * x = 1 at hx
  rw [mul_comm, mul_inv_cancel_left] at hx
  exact absurd hx (by decide)

variable {G : Type} [Group G] (B U : Subgroup G) [(U.subgroupOf B).Normal]

/-- The disc with one unmarked hole, trivial monodromy and the standard flag. -/
def discRep : FramedRepresentation G B 0 1 (fun _ : Unit => some 0) :=
  ⟨Fin.elim0, Fin.elim0, fun _ => 1, fun _ => ((1 : G) : G ⧸ B), by simp,
    fun _ _ _ => one_smul G _⟩

/-- Trivial monodromy is unipotent (`κ = 1`).
Catalogue: qt-def-moduli-space-u-g-of-unipotent-framed-g-local-systems. -/
theorem discRep_isUnipotent : (discRep B).IsUnipotent U := by
  refine ⟨fun _ => ⟨1, by simp [discRep, U.one_mem]⟩, fun j => ?_⟩
  show ConjClasses.mk _ = ConjClasses.mk 1
  congr 1
  rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
  simp [discRep, U.one_mem]

/-- The trivial framed representation is an object of `U_{G,Ŝ}`.
Catalogue: qt-def-moduli-space-u-g-of-unipotent-framed-g-local-systems. -/
theorem discRep_mem_unipotentStack :
    ∃ p : unipotentStack G B 0 1 (fun _ : Unit => some 0) U, p.obj.back = discRep B :=
  ⟨⟨ActionCategory.objEquiv G _ (discRep B), discRep_isUnipotent B U⟩, rfl⟩

/-- Edge (trivial monodromy): the trivial framed disc is an object of `U_{G,Ŝ}` with the source's
`U := [B, B]`, for every `G` and `B`.
Catalogue: qt-def-moduli-space-u-g-of-unipotent-framed-g-local-systems. -/
theorem discRep_mem_unipotentFramedStack :
    ∃ p : unipotentFramedStack G B 0 1 (fun _ : Unit => some 0), p.obj.back = discRep B :=
  haveI := commutator_subgroupOf_normal B
  ⟨⟨ActionCategory.objEquiv G _ (discRep B), discRep_isUnipotent B ⁅B, B⁆⟩, rfl⟩

/-- Inside the source's setting, `G = GL₁(ℚ) = ℚˣ`, a split torus and its own Borel `B = ⊤`, so
`[B, B] = 1`: there is a framed annulus with hole monodromy `X_{γ₁} = 2`, which is not unipotent,
and it lies outside `U_{G,Ŝ}`. (`J = Unit`: hole 2 carries no flag.)
Catalogue: qt-def-moduli-space-u-g-of-unipotent-framed-g-local-systems. -/
theorem exists_not_mem_unipotentFramedStack :
    ∃ r : FramedRepresentation ℚˣ ⊤ 0 2 (fun _ : Unit => some 0), (r.γ 0 : ℚ) = 2 ∧
      ∀ p : unipotentFramedStack ℚˣ ⊤ 0 2 (fun _ : Unit => some 0), p.obj.back ≠ r := by
  refine ⟨⟨Fin.elim0, Fin.elim0, ![Units.mk0 2 two_ne_zero, (Units.mk0 2 two_ne_zero)⁻¹],
      fun _ => ((1 : ℚˣ) : ℚˣ ⧸ (⊤ : Subgroup ℚˣ)), ?_,
      fun _ _ _ => @Subsingleton.elim _ QuotientGroup.subsingleton_quotient_top _ _⟩, rfl, ?_⟩
  · simp only [List.ofFn_zero, List.ofFn_succ, List.prod_nil, List.prod_cons, one_mul,
      mul_one, Matrix.cons_val_zero]
    exact mul_inv_cancel _
  · intro p hp
    obtain ⟨x, hx⟩ := p.property.1 0
    have hbot : ⁅(⊤ : Subgroup ℚˣ), (⊤ : Subgroup ℚˣ)⁆ = ⊥ :=
      (Subgroup.commutator_le.2 fun a _ b _ => (Subgroup.mem_bot).2
        (commutatorElement_eq_one_iff_mul_comm.2 (mul_comm a b))).antisymm bot_le
    rw [hp, hbot, Subgroup.mem_bot, mul_comm, mul_inv_cancel_left] at hx
    have h2 := congrArg Units.val hx
    norm_num at h2

end FramedRepresentation.Sanity

namespace GLocalSystem.Sanity

open Matrix
open scoped MatrixGroups

/-- The discrete topology on `SL₂(ℤ)`, the structure group of the local systems below. -/
abbrev discreteTop : TopologicalSpace SL(2, ℤ) := ⊥

attribute [local instance] discreteTop

/-- `discreteTop` is discrete. -/
theorem discreteTop_discrete : DiscreteTopology SL(2, ℤ) := ⟨rfl⟩

attribute [local instance] discreteTop_discrete

/-- The Borel subgroup of `SL₂(ℤ)`: upper triangular matrices (stabiliser of the line `ℤ e₁`). -/
def borel : Subgroup SL(2, ℤ) where
  carrier := {g | g 1 0 = 0}
  mul_mem' {a b} ha hb := by
    change (a.1 * b.1) 1 0 = 0
    change a.1 1 0 = 0 at ha
    change b.1 1 0 = 0 at hb
    rw [mul_apply, Fin.sum_univ_two, ha, hb, zero_mul, mul_zero, add_zero]
  one_mem' := by
    change (1 : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0
    simp
  inv_mem' {a} ha := by
    change (adjugate a.1) 1 0 = 0
    change a.1 1 0 = 0 at ha
    rw [adjugate_fin_two]
    simp [ha]

/-- The Weyl element `[[0,-1],[1,0]]`. -/
def weyl : SL(2, ℤ) := ⟨!![0, -1; 1, 0], by simp [det_fin_two_of]⟩

/-- The lower unipotent `[[1,0],[1,1]]`. -/
def lowerUnip : SL(2, ℤ) := ⟨!![1, 0; 1, 1], by simp [det_fin_two_of]⟩

/-- Three marked points `0, 1, 2` of `ℂ`. -/
def threePts : Set ℂ := {0, 1, 2}

instance : DiscreteTopology threePts := by
  unfold threePts; infer_instance

/-- The trivial `G`-local system on `X` framed by `s : Y → G` over a discrete `Y`. -/
def framedTrivial {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] {X : Type}
    [TopologicalSpace X] (P : Subgroup G) (Y : Set X) [DiscreteTopology Y] (s : Y → G) :
    GLocalSystem.Flagged G P Y :=
  ⟨trivialBundle G X,
    ⟨fun y => Quotient.mk _ ⟨y, s y⟩, continuous_of_discreteTopology, fun _ => rfl⟩⟩

/-- The three flags `B`, `w B`, `u B` (the points `∞`, `0`, `1` of `P¹(ℚ)`). -/
def threeFlags (y : threePts) : SL(2, ℤ) :=
  if (y : ℂ) = 0 then 1 else if (y : ℂ) = 1 then weyl else lowerUnip

/-- The three flags are pairwise distinct points of `SL₂(ℤ) ⧸ B`. -/
theorem flags_distinct :
    ((1 : SL(2, ℤ)) : SL(2, ℤ) ⧸ borel) ≠ (weyl : SL(2, ℤ) ⧸ borel) ∧
      ((1 : SL(2, ℤ)) : SL(2, ℤ) ⧸ borel) ≠ (lowerUnip : SL(2, ℤ) ⧸ borel) ∧
      (weyl : SL(2, ℤ) ⧸ borel) ≠ (lowerUnip : SL(2, ℤ) ⧸ borel) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> rw [QuotientGroup.eq] at h
  · change (adjugate (1 : Matrix (Fin 2) (Fin 2) ℤ) * !![0, -1; 1, 0] :
      Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0 at h
    simp [mul_apply, Fin.sum_univ_two] at h
  · change (adjugate (1 : Matrix (Fin 2) (Fin 2) ℤ) * !![1, 0; 1, 1] :
      Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0 at h
    simp [mul_apply, Fin.sum_univ_two] at h
  · change (adjugate !![0, -1; 1, 0] * !![1, 0; 1, 1] : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0 at h
    simp [adjugate_fin_two_of, mul_apply, Fin.sum_univ_two] at h

/-- The trivial `SL₂(ℤ)`-local system on `ℂ` framed by the three pairwise distinct flags
`∞, 0, 1 ∈ P¹(ℚ)` at the points `0, 1, 2`: a triple of flags, as in FG's `Conf₃(B)`. (FG §1, Example after Definition 1.2, pdf p. 8: a disc with
`k = 3` boundary points, `L` trivial, the framing a configuration of three flags).
Catalogue: qt-def-framed-local-system. -/
def threeFlagged : GLocalSystem.Flagged SL(2, ℤ) borel threePts :=
  framedTrivial borel threePts threeFlags

/-- The three flags of `threeFlagged` are the points `∞`, `0`, `1` of `SL₂(ℤ) ⧸ B`, the classes
of `1`, `w` and `u`, over the marked points `0`, `1` and `2`, and they are pairwise distinct: a
generic triple of flags. -/
theorem threeFlagged_flag :
    fibreClass borel (threeFlagged.flag.1 ⟨0, by simp [threePts]⟩) = ((1 : SL(2, ℤ)) : _ ⧸ borel) ∧
      fibreClass borel (threeFlagged.flag.1 ⟨1, by simp [threePts]⟩) = (weyl : _ ⧸ borel) ∧
      fibreClass borel (threeFlagged.flag.1 ⟨2, by simp [threePts]⟩) = (lowerUnip : _ ⧸ borel) ∧
      fibreClass borel (threeFlagged.flag.1 ⟨0, by simp [threePts]⟩) ≠
        fibreClass borel (threeFlagged.flag.1 ⟨1, by simp [threePts]⟩) ∧
      fibreClass borel (threeFlagged.flag.1 ⟨0, by simp [threePts]⟩) ≠
        fibreClass borel (threeFlagged.flag.1 ⟨2, by simp [threePts]⟩) ∧
      fibreClass borel (threeFlagged.flag.1 ⟨1, by simp [threePts]⟩) ≠
        fibreClass borel (threeFlagged.flag.1 ⟨2, by simp [threePts]⟩) := by
  have h0 : fibreClass borel (threeFlagged.flag.1 ⟨0, by simp [threePts]⟩) =
      ((1 : SL(2, ℤ)) : _ ⧸ borel) := by
    change ((threeFlags ⟨0, _⟩ : SL(2, ℤ)) : _ ⧸ borel) = _
    rw [threeFlags, if_pos rfl]
  have h1 : fibreClass borel (threeFlagged.flag.1 ⟨1, by simp [threePts]⟩) =
      (weyl : _ ⧸ borel) := by
    change ((threeFlags ⟨1, _⟩ : SL(2, ℤ)) : _ ⧸ borel) = _
    rw [threeFlags, if_neg one_ne_zero, if_pos rfl]
  have h2 : fibreClass borel (threeFlagged.flag.1 ⟨2, by simp [threePts]⟩) =
      (lowerUnip : _ ⧸ borel) := by
    change ((threeFlags ⟨2, _⟩ : SL(2, ℤ)) : _ ⧸ borel) = _
    rw [threeFlags, if_neg two_ne_zero, if_neg (by norm_num)]
  refine ⟨h0, h1, h2, ?_, ?_, ?_⟩
  · rw [h0, h1]; exact flags_distinct.1
  · rw [h0, h2]; exact flags_distinct.2.1
  · rw [h1, h2]; exact flags_distinct.2.2

/-- The flags matter: the trivial `SL₂(ℤ)`-local system on the plane framed by one and the same
flag `∞` at the three points `0`, `1`, `2` is not isomorphic to `threeFlagged`, which has the
same local system. An isomorphism over the connected plane is the multiplication by one element
`c` of the group, so it carries three equal flags to three equal flags, whereas the flags
`∞`, `0`, `1` of `threeFlagged` are pairwise distinct. -/
theorem not_iso_threeFlagged :
    ¬ (framedTrivial borel threePts fun _ => (1 : SL(2, ℤ))).Iso threeFlagged := by
  rintro ⟨f, hproj, -, hflag⟩
  have hsnd : @Continuous (TotalSpace SL(2, ℤ) (Trivial ℂ SL(2, ℤ))) SL(2, ℤ) _ _ fun p => p.2 :=
    (continuous_snd.comp (Trivial.homeomorphProd ℂ SL(2, ℤ)).continuous).congr fun _ => rfl
  have hsec : Continuous fun x : ℂ => (⟨x, 1⟩ : TotalSpace SL(2, ℤ) (Trivial ℂ SL(2, ℤ))) :=
    ((Trivial.homeomorphProd ℂ SL(2, ℤ)).symm.continuous.comp
      (continuous_id.prodMk continuous_const)).congr fun _ => rfl
  have hφ : @Continuous ℂ SL(2, ℤ) _ _ fun x => (f ⟨x, 1⟩).2 :=
    hsnd.comp (f.continuous.comp hsec)
  have hf : ∀ x : ℂ, f ⟨x, 1⟩ = ⟨x, (f ⟨x, 1⟩).2⟩ := fun x => by
    have h := hproj ⟨x, 1⟩
    generalize f ⟨x, 1⟩ = p at h ⊢
    obtain ⟨a, b⟩ := p
    change a = x at h
    subst h
    rfl
  have key : ∀ y : threePts, (threeFlags y)⁻¹ * (f ⟨(y : ℂ), 1⟩).2 ∈ borel := fun y =>
    (quotientBundle_mk_eq_iff borel (y : ℂ) (threeFlags y) (f ⟨(y : ℂ), 1⟩).2).1
      ((hflag y ⟨(y : ℂ), 1⟩ rfl).trans (congrArg (Quotient.mk _) (hf y)))
  have e0 := key ⟨0, by simp [threePts]⟩
  have e1 := key ⟨1, by simp [threePts]⟩
  have hc := PreconnectedSpace.constant inferInstance hφ (x := (0 : ℂ)) (y := 1)
  rw [show threeFlags ⟨0, by simp [threePts]⟩ = 1 from if_pos rfl, inv_one, one_mul] at e0
  rw [show threeFlags ⟨1, by simp [threePts]⟩ = weyl from
    (if_neg one_ne_zero).trans (if_pos rfl)] at e1
  change (f ⟨(0 : ℂ), 1⟩).2 ∈ borel at e0
  change weyl⁻¹ * (f ⟨(1 : ℂ), 1⟩).2 ∈ borel at e1
  rw [← hc] at e1
  refine flags_distinct.1 (QuotientGroup.eq.2 ?_)
  have := borel.mul_mem e0 (borel.inv_mem e1)
  rw [_root_.mul_inv_rev, inv_inv, mul_inv_cancel_left] at this
  rw [inv_one, one_mul]
  exact this

/-- `ℝ` as a multiplicative group with the discrete topology. -/
def RDisc : Type := Multiplicative ℝ

instance : CommGroup RDisc := inferInstanceAs (CommGroup (Multiplicative ℝ))

instance : TopologicalSpace RDisc := ⊥

instance : DiscreteTopology RDisc := ⟨rfl⟩

/-- The identity `ℝ^δ ≃* ℝ`, onto `ℝ` with its usual topology. -/
def rIota : RDisc ≃* Multiplicative ℝ := MulEquiv.refl (Multiplicative ℝ)

/-- The homomorphism `ℤ → ℝ^δ`, `n ↦ n m`. -/
def rho (m : ℝ) : Multiplicative ℤ →ₜ* RDisc where
  toFun n := (Multiplicative.ofAdd ((n.toAdd : ℝ) * m) : Multiplicative ℝ)
  map_one' := by simp; rfl
  map_mul' a b := by
    change Multiplicative.ofAdd (((a * b).toAdd : ℝ) * m) =
      Multiplicative.ofAdd ((a.toAdd : ℝ) * m) * Multiplicative.ofAdd ((b.toAdd : ℝ) * m)
    rw [← ofAdd_add, toAdd_mul]; push_cast; ring_nf
  continuous_toFun := continuous_of_discreteTopology

/-- The `ℝ^δ`-local system on the circle with monodromy `m`: the universal cover
`ℝ → ℝ/ℤ` (`signSystem false`, a `ℤ`-local system) extended along `n ↦ n m`. -/
def sliceSystem (m : ℝ) : GLocalSystem RDisc Circ :=
  PrincipalBundle.extendGroupBundle (rho m) (signSystem false)

/-- The coordinate `t` of a point `t` of the total space `ℝ` of `signSystem false`. -/
def tcoord (p : (signSystem false).E) : ℝ := (p : ℝ × PUnit).1

/-- `tcoord` is continuous. -/
theorem continuous_tcoord : Continuous tcoord :=
  continuous_fst (X := ℝ) (Y := PUnit)

/-- `p · g` has coordinate `t + g` (the deck group `ℤ` of `ℝ → ℝ/ℤ` translates). -/
theorem tcoord_smul (g : Multiplicative ℤ) (p : (signSystem false).E) :
    tcoord (op g • p) = tcoord p + (g.toAdd : ℝ) := by
  change (p : ℝ × PUnit).1 - (((sgn false : ℤ) * (g⁻¹).toAdd : ℤ) : ℝ) = _
  simp [sgn, sub_eq_add_neg, tcoord]

/-- A point of `ℝ × pt` is its coordinate. -/
theorem tcoord_injective : Function.Injective tcoord :=
  fun _ _ h => Prod.ext h (Subsingleton.elim _ _)

/-- The lift `t ↦ [t, 0]` of the loop `t ↦ [t]` ends at `[0, 0] · m`: the monodromy of
`sliceSystem m` is `m`. -/
theorem sliceSystem_monodromy (m : ℝ) :
    ∃ γ : ℝ → (sliceSystem m).E, Continuous γ ∧ (∀ t, (sliceSystem m).proj (γ t) = (t : Circ)) ∧
      γ 1 = op (rIota.symm (Multiplicative.ofAdd m)) • γ 0 := by
  refine ⟨fun t => PrincipalBundle.extendGroup.mk (rho m)
    ((((t, PUnit.unit) : ℝ × PUnit) : (signSystem false).E), 1),
    continuous_quot_mk.comp ((continuous_id.prodMk continuous_const).prodMk continuous_const),
    fun _ => rfl, ?_⟩
  apply Quot.sound
  refine ⟨Multiplicative.ofAdd 1, Prod.ext (tcoord_injective ?_) ?_⟩
  · rw [tcoord_smul]
    simp [tcoord]
  · apply Multiplicative.toAdd.injective
    change (0 : ℝ) + m = ((1 : ℤ) : ℝ) * m + 0
    simp

end GLocalSystem.Sanity

namespace FramedRepresentation.Sanity

open Matrix
open scoped MatrixGroups

/-- `X_α = [[2,1],[1,1]]`. -/
def torusA : SL(2, ℤ) := ⟨!![2, 1; 1, 1], by simp [det_fin_two_of]⟩

/-- `X_β = [[2,-1],[-1,1]]`. -/
def torusB : SL(2, ℤ) := ⟨!![2, -1; -1, 1], by simp [det_fin_two_of]⟩

/-- `X_γ = [[-1,6],[0,-1]]`, the parabolic monodromy around the puncture. -/
def torusC : SL(2, ℤ) := ⟨!![-1, 6; 0, -1], by simp [det_fin_two_of]⟩

/-- `⁅X_α, X_β⁆ X_γ = 1`: the relation (2.4) of the modular torus. -/
theorem torus_relation : ⁅torusA, torusB⁆ * torusC = 1 := by
  apply Subtype.ext
  change !![2, 1; 1, 1] * !![2, -1; -1, 1] * adjugate !![2, 1; 1, 1] *
    adjugate !![2, -1; -1, 1] * !![-1, 6; 0, -1] = (1 : Matrix (Fin 2) (Fin 2) ℤ)
  simp only [adjugate_fin_two_of, mul_fin_two, one_fin_two]
  norm_num

/-- The modular once-punctured torus (`g = 1`, one unmarked hole) as a framed representation into
`SL₂(ℤ)`: `⁅X_α, X_β⁆ X_γ = 1` with `X_γ` parabolic fixing the standard flag `B`. (FG Definition 2.2, pdf p. 37, for `S` the
once-punctured torus, `G = SL₂`, `F = ℚ`).
Catalogue: qt-def-framed-representation-of-1-s-x-into-g. -/
def modularTorus :
    FramedRepresentation SL(2, ℤ) GLocalSystem.Sanity.borel 1 1 (fun _ : Unit => some 0) where
  α _ := torusA
  β _ := torusB
  γ _ := torusC
  flag _ := ((1 : SL(2, ℤ)) : SL(2, ℤ) ⧸ GLocalSystem.Sanity.borel)
  relation := by simpa using torus_relation
  mem_stabilizer _ _ _ := by
    rw [MulAction.Quotient.smul_mk, QuotientGroup.eq, smul_eq_mul, mul_one, mul_one]
    exact GLocalSystem.Sanity.borel.inv_mem (show torusC 1 0 = 0 from rfl)

/-- Inside the source's setting, `G = GL₂(ℚ)` with its Borel `B` of upper triangular matrices:
there is a framed annulus with hole monodromy the unipotent `[[1,1],[0,1]] ≠ 1`, and it lies in
`U_{G,Ŝ}`. (`J = Unit`: hole 2 carries no flag.)
Catalogue: qt-def-moduli-space-u-g-of-unipotent-framed-g-local-systems. -/
theorem exists_unipotent_mem_unipotentFramedStack :
    ∃ (B : Subgroup (GL (Fin 2) ℚ)) (_ : ∀ g, g ∈ B ↔ (g : Matrix (Fin 2) (Fin 2) ℚ) 1 0 = 0)
      (r : FramedRepresentation (GL (Fin 2) ℚ) B 0 2 (fun _ : Unit => some 0)),
      (r.γ 0 : Matrix (Fin 2) (Fin 2) ℚ) = !![1, 1; 0, 1] ∧
      ∃ p : unipotentFramedStack (GL (Fin 2) ℚ) B 0 2 (fun _ : Unit => some 0), p.obj.back = r := by
  let B : Subgroup (GL (Fin 2) ℚ) :=
    { carrier := {g | (g : Matrix (Fin 2) (Fin 2) ℚ) 1 0 = 0}
      mul_mem' := fun {a b} ha hb => by
        change (a.1 * b.1) 1 0 = 0
        change a.1 1 0 = 0 at ha
        change b.1 1 0 = 0 at hb
        rw [mul_apply, Fin.sum_univ_two, ha, hb, zero_mul, mul_zero, add_zero]
      one_mem' := by
        change (1 : Matrix (Fin 2) (Fin 2) ℚ) 1 0 = 0
        rfl
      inv_mem' := fun {a} ha => by
        change a.1 1 0 = 0 at ha
        change (a⁻¹).1 1 0 = 0
        have h := congrFun (congrFun a.mul_inv 1) 0
        have h' := congrFun (congrFun a.mul_inv 1) 1
        rw [mul_apply, Fin.sum_univ_two, ha, zero_mul, zero_add] at h h'
        rw [one_apply_ne (show (1 : Fin 2) ≠ 0 by decide)] at h
        rw [one_apply_eq] at h'
        exact (mul_eq_zero.1 h).resolve_left (left_ne_zero_of_mul_eq_one h') }
  let a : GL (Fin 2) ℚ := ⟨!![2, 0; 0, 1], !![1 / 2, 0; 0, 1], by
    simp only [mul_fin_two, one_fin_two]; norm_num, by
    simp only [mul_fin_two, one_fin_two]; norm_num⟩
  let u : GL (Fin 2) ℚ := ⟨!![1, 1; 0, 1], !![1, -1; 0, 1], by
    simp only [mul_fin_two, one_fin_two]; norm_num, by
    simp only [mul_fin_two, one_fin_two]; norm_num⟩
  have ha : a ∈ B := show (!![2, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℚ) 1 0 = 0 from rfl
  have hu : u ∈ B := show (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℚ) 1 0 = 0 from rfl
  have hcomm : ⁅a, u⁆ = u := by
    apply Units.ext
    simp only [commutatorElement_def, Units.val_mul, a, u, mul_fin_two]
    norm_num
  have huc : u ∈ (⁅B, B⁆ : Subgroup (GL (Fin 2) ℚ)) :=
    hcomm ▸ Subgroup.commutator_mem_commutator ha hu
  let r : FramedRepresentation (GL (Fin 2) ℚ) B 0 2 (fun _ : Unit => some 0) :=
    ⟨Fin.elim0, Fin.elim0, ![u, u⁻¹], fun _ => ((1 : GL (Fin 2) ℚ) : GL (Fin 2) ℚ ⧸ B), by
      simp only [List.ofFn_zero, List.ofFn_succ, List.prod_nil, List.prod_cons, one_mul,
        mul_one, Matrix.cons_val_zero]
      exact mul_inv_cancel _, fun _ k hk => by
        cases hk
        rw [MulAction.Quotient.smul_mk, QuotientGroup.eq, smul_eq_mul, mul_one, mul_one]
        exact B.inv_mem hu⟩
  refine ⟨B, fun _ => Iff.rfl, r, rfl, ⟨ActionCategory.objEquiv _ _ r, ?_, ?_⟩, rfl⟩
  · intro k
    refine ⟨1, ?_⟩
    rw [inv_one, one_mul, mul_one]
    fin_cases k
    · exact huc
    · exact Subgroup.inv_mem _ huc
  · intro j
    have := commutator_subgroupOf_normal B
    show ConjClasses.mk _ = ConjClasses.mk 1
    congr 1
    rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
    have hb : ((r.flag j.1).out : GL (Fin 2) ℚ) ∈ B := by
      have := QuotientGroup.out_eq' (r.flag j.1)
      rw [show r.flag j.1 = ((1 : GL (Fin 2) ℚ) : GL (Fin 2) ℚ ⧸ B) from rfl,
        QuotientGroup.eq, mul_one] at this
      simpa only [inv_inv] using B.inv_mem this
    have hn := (commutator_subgroupOf_normal B).conj_mem ⟨u, hu⟩
      (by rw [Subgroup.mem_subgroupOf]; exact huc) ⟨_, B.inv_mem hb⟩
    rw [Subgroup.mem_subgroupOf] at hn
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, inv_inv] at hn
    exact hn

end FramedRepresentation.Sanity

namespace GLocalSystem.Sanity

/-- The generator `t` of `ℤ` (written multiplicatively) is not an even power: `t ∉ ⟨t²⟩`. -/
theorem ofAdd_one_notMem_zpowers_two :
    Multiplicative.ofAdd (1 : ℤ) ∉ Subgroup.zpowers (Multiplicative.ofAdd (2 : ℤ)) := by
  intro h
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 h
  have h2 := congrArg Multiplicative.toAdd hk
  rw [toAdd_zpow, toAdd_ofAdd, toAdd_ofAdd, smul_eq_mul] at h2
  omega

/-- Test for the projection `L/P → X`: on the same `L/P` (the trivial `ℤ`-local system on `ℝ`,
`P = 2ℤ`), the class `[3, 1]` lies over `3` and the class `[-1/2, 5]` over `-1/2`: the projection
reads off the base point of a representative. A constant or default projection (to `0`) gives
neither value.
Catalogue: qt-def-associated-flag-bundle-l-b-and-principal-affine-bundle-l-a. -/
theorem quotientBundle_proj_values :
    quotientBundle.proj (trivialBundle (Multiplicative ℤ) ℝ)
        (Subgroup.zpowers (Multiplicative.ofAdd (2 : ℤ)))
        (Quotient.mk _ ⟨(3 : ℝ), Multiplicative.ofAdd (1 : ℤ)⟩) = 3 ∧
      quotientBundle.proj (trivialBundle (Multiplicative ℤ) ℝ)
        (Subgroup.zpowers (Multiplicative.ofAdd (2 : ℤ)))
        (Quotient.mk _ ⟨(-1 / 2 : ℝ), Multiplicative.ofAdd (5 : ℤ)⟩) = -1 / 2 :=
  ⟨rfl, rfl⟩

/-- Test for flat sections: `L` the trivial `ℤ`-local system on the connected line `ℝ`,
`P = 2ℤ`, `Y = ℝ`. There is a flat section of `L/P` through the class `[0, 1]` (the constant one),
but none that passes through `[0, 0]` at `0` and jumps to `[1, 1]` at `1`: a flat section is
continuous and `L/P → ℝ` has discrete fibre `ℤ/2ℤ`, so its fibre class is constant along `ℝ`.
A definition that takes arbitrary (not continuous) sections allows the jumping one.
Catalogue: qt-def-framed-g-local-system-on-a-marked-surface-via-a-flat-section. -/
theorem flatSection_evenFibre :
    (∃ β : (trivialBundle (Multiplicative ℤ) ℝ).FlatSection
        (Subgroup.zpowers (Multiplicative.ofAdd (2 : ℤ))) Set.univ,
        β.1 ⟨0, Set.mem_univ 0⟩ = Quotient.mk _ ⟨(0 : ℝ), Multiplicative.ofAdd (1 : ℤ)⟩) ∧
      ¬ ∃ β : (trivialBundle (Multiplicative ℤ) ℝ).FlatSection
        (Subgroup.zpowers (Multiplicative.ofAdd (2 : ℤ))) Set.univ,
        β.1 ⟨0, Set.mem_univ 0⟩ = Quotient.mk _ ⟨(0 : ℝ), Multiplicative.ofAdd (0 : ℤ)⟩ ∧
          β.1 ⟨1, Set.mem_univ 1⟩ = Quotient.mk _ ⟨(1 : ℝ), Multiplicative.ofAdd (1 : ℤ)⟩ := by
  have hc : ∀ g : Multiplicative ℤ, Continuous fun y : (Set.univ : Set ℝ) =>
      (Quotient.mk _ ⟨(y : ℝ), g⟩ : (trivialBundle (Multiplicative ℤ) ℝ).quotientBundle
        (Subgroup.zpowers (Multiplicative.ofAdd (2 : ℤ)))) := fun g =>
    continuous_quotient_mk'.comp
      (((Trivial.homeomorphProd ℝ (Multiplicative ℤ)).symm.continuous.comp
        (continuous_subtype_val.prodMk continuous_const)).congr fun _ => rfl)
  refine ⟨⟨⟨_, hc (Multiplicative.ofAdd 1), fun _ => rfl⟩, rfl⟩, ?_⟩
  rintro ⟨β, h0, h1⟩
  have hβ : β = ⟨_, hc (Multiplicative.ofAdd 0), fun _ => rfl⟩ :=
    (flatSection_eval_bijective _ ⟨0, Set.mem_univ 0⟩).1 (by
      change fibreClass _ (β.1 _) = fibreClass _ (Quotient.mk _ _)
      rw [h0])
  rw [hβ] at h1
  have h2 := (quotientBundle_mk_eq_iff _ _ _ _).1 h1
  rw [ofAdd_zero, inv_one, one_mul] at h2
  exact ofAdd_one_notMem_zpowers_two h2

/-- Test for isomorphism of framed local systems: `L` the trivial `ℤ`-local system on the
connected line `ℝ`, `P = 1` (so `L/P = L` and a framing picks a point of `L`), framed over the two
points `Y = {0, 1}`. Framing by `[0, 1]`, `[1, 1]` is isomorphic to framing by `[0, t]`, `[1, t]`
(`t = 1 ∈ ℤ` written multiplicatively): left multiplication by `t` on `ℝ × ℤ` is equivariant, over
`ℝ`, and carries the one to the other. It is not isomorphic to framing by `[0, 1]`, `[1, t]`: a
homeomorphism over the connected `ℝ` acts on the discrete fibres by one constant map, which
cannot fix the point over `0` and move the point over `1`. An `Iso` that drops the framing
condition, or asks only for a bijection over `ℝ`, identifies them.
Catalogue: qt-def-framed-local-system. -/
theorem flagged_iso_twoPoints :
    (framedTrivial ⊥ ({0, 1} : Set ℝ) fun _ => (1 : Multiplicative ℤ)).Iso
        (framedTrivial ⊥ ({0, 1} : Set ℝ) fun _ => Multiplicative.ofAdd (1 : ℤ)) ∧
      ¬ (framedTrivial ⊥ ({0, 1} : Set ℝ) fun _ => (1 : Multiplicative ℤ)).Iso
        (framedTrivial ⊥ ({0, 1} : Set ℝ) fun y => Multiplicative.ofAdd ⌊(y : ℝ)⌋) := by
  have hinj' : ∀ (L : GLocalSystem (Multiplicative ℤ) ℝ) (p q : L.E),
      (Quotient.mk _ p : L.quotientBundle ⊥) = Quotient.mk _ q → p = q := by
    intro L p q h
    obtain ⟨m, hm⟩ := Quotient.exact h
    have h1 : (m : (Multiplicative ℤ)ᵐᵒᵖ) = 1 :=
      MulOpposite.unop_injective
        (Subgroup.mem_bot.1 (m.2 : (m : (Multiplicative ℤ)ᵐᵒᵖ).unop ∈ (⊥ : Subgroup _)))
    rw [← hm, show m = 1 from Subtype.ext h1]
    exact one_smul _ q
  have hinj := hinj' (trivialBundle (Multiplicative ℤ) ℝ)
  have hsnd : Continuous fun p : TotalSpace (Multiplicative ℤ) (Trivial ℝ (Multiplicative ℤ)) =>
      (p.2 : Multiplicative ℤ) :=
    (continuous_snd.comp (Trivial.homeomorphProd ℝ (Multiplicative ℤ)).continuous).congr
      fun _ => rfl
  constructor
  · let f := (Trivial.homeomorphProd ℝ (Multiplicative ℤ)).trans
      (((Homeomorph.refl ℝ).prodCongr (Homeomorph.mulLeft (Multiplicative.ofAdd (1 : ℤ)))).trans
        (Trivial.homeomorphProd ℝ (Multiplicative ℤ)).symm)
    refine ⟨f, fun _ => rfl, fun g p => ?_, fun y p hp => ?_⟩
    · change (⟨p.1, Multiplicative.ofAdd 1 * ((p.2 : Multiplicative ℤ) * g.unop)⟩ :
        TotalSpace (Multiplicative ℤ) (Trivial ℝ (Multiplicative ℤ))) =
          ⟨p.1, Multiplicative.ofAdd 1 * p.2 * g.unop⟩
      rw [mul_assoc]
    · have hp' := hinj _ _ hp
      subst hp'
      change Quotient.mk _ _ = Quotient.mk _
        (⟨(y : ℝ), Multiplicative.ofAdd 1 * 1⟩ :
          TotalSpace (Multiplicative ℤ) (Trivial ℝ (Multiplicative ℤ)))
      rw [mul_one]
  · rintro ⟨f, hproj, -, hflag⟩
    have hsec : Continuous fun x : ℝ =>
        (⟨x, 1⟩ : TotalSpace (Multiplicative ℤ) (Trivial ℝ (Multiplicative ℤ))) :=
      ((Trivial.homeomorphProd ℝ (Multiplicative ℤ)).symm.continuous.comp
        (continuous_id.prodMk continuous_const)).congr fun _ => rfl
    have hφ : Continuous fun x : ℝ =>
        ((f ⟨x, 1⟩).2 : Multiplicative ℤ) :=
      hsnd.comp (f.continuous.comp hsec)
    have hc := PreconnectedSpace.constant inferInstance hφ (x := 0) (y := 1)
    have h0 := hinj _ _ (hflag ⟨0, by simp⟩ ⟨0, 1⟩ rfl).symm
    have h1 := hinj _ _ (hflag ⟨1, by simp⟩ ⟨1, 1⟩ rfl).symm
    have e0 : ((f ⟨0, 1⟩).2 : Multiplicative ℤ) = Multiplicative.ofAdd ⌊(0 : ℝ)⌋ := by
      rw [h0]
    have e1 : ((f ⟨1, 1⟩).2 : Multiplicative ℤ) = Multiplicative.ofAdd ⌊(1 : ℝ)⌋ := by
      rw [h1]
    have := congrArg Multiplicative.toAdd (e0.symm.trans (hc.trans e1))
    simp at this

/-- Test for the moduli of framed local systems: the same three framed trivial `ℤ`-local
systems on `ℝ` over `Y = {0, 1}`, `P = 1`. Framing by `([0, 1], [1, 1])` and by `([0, t], [1, t])`
give the same point of the moduli; framing by `([0, 1], [1, t])` gives another point. So the
moduli has two distinct points, told apart by the relative position of the two framings. A
collapsed moduli (one point) fails the second half; a moduli that does not divide by isomorphism
(the framed systems themselves) fails the first.
Catalogue: qt-def-framed-local-system, qt-def-decorated-local-system. -/
theorem flagged_moduli_twoPoints :
    (Quot.mk _ (framedTrivial ⊥ ({0, 1} : Set ℝ) fun _ => (1 : Multiplicative ℤ)) :
        Flagged.moduli (Multiplicative ℤ) ⊥ ({0, 1} : Set ℝ)) =
        Quot.mk _ (framedTrivial ⊥ ({0, 1} : Set ℝ) fun _ => Multiplicative.ofAdd (1 : ℤ)) ∧
      (Quot.mk _ (framedTrivial ⊥ ({0, 1} : Set ℝ) fun _ => (1 : Multiplicative ℤ)) :
        Flagged.moduli (Multiplicative ℤ) ⊥ ({0, 1} : Set ℝ)) ≠
        Quot.mk _ (framedTrivial ⊥ ({0, 1} : Set ℝ) fun y => Multiplicative.ofAdd ⌊(y : ℝ)⌋) := by
  have heq : Equivalence (Flagged.Iso (G := Multiplicative ℤ) (P := ⊥)
      (Y := ({0, 1} : Set ℝ))) :=
    { refl := fun F => ⟨Homeomorph.refl _, fun _ => rfl, fun _ _ => rfl, fun _ _ hp => hp⟩
      symm := flagged_iso_symm
      trans := fun ⟨f, hf1, hf2, hf3⟩ ⟨g, hg1, hg2, hg3⟩ =>
        ⟨f.trans g, fun p => (hg1 (f p)).trans (hf1 p), fun m p => by
          change g (f (m • p)) = m • g (f p)
          rw [hf2, hg2], fun y p hp => hg3 y (f p) (hf3 y p hp)⟩ }
  refine ⟨Quot.sound flagged_iso_twoPoints.1, fun h => flagged_iso_twoPoints.2 ?_⟩
  exact (heq.eqvGen_iff).1 (Quot.eqvGen_exact h)

/-- The flag is part of a framed local system: the trivial `ℤ`-local system on the line carries
two framings over the points `0` and `1` which no isomorphism takes to one another. If the flag
were forgotten, two framed local systems with the same local system would be the same. -/
theorem exists_flagged_same_system_not_iso :
    ∃ F F' : Flagged (Multiplicative ℤ) ⊥ ({0, 1} : Set ℝ),
      F.toGLocalSystem = F'.toGLocalSystem ∧ ¬ F.Iso F' :=
  ⟨framedTrivial ⊥ ({0, 1} : Set ℝ) fun _ => (1 : Multiplicative ℤ),
    framedTrivial ⊥ ({0, 1} : Set ℝ) fun y => Multiplicative.ofAdd ⌊(y : ℝ)⌋, rfl,
    flagged_iso_twoPoints.2⟩

end GLocalSystem.Sanity

namespace MarkedDiscSanity

open Set GLocalSystem GLocalSystem.Sanity FockGoncharovSurfaceSanity
open scoped Manifold

/-- The trivial `G`-local system on `X` framed over `Y` by a continuous `s : Y → G`, the
flag at `y` being the class `[y, s y]`. -/
def framedTrivialOf {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] {X : Type}
    [TopologicalSpace X] (P : Subgroup G) (Y : Set X) (s : Y → G) (hs : Continuous s) :
    Flagged G P Y :=
  ⟨trivialBundle G X, ⟨fun y => Quotient.mk _ ⟨y, s y⟩, continuous_quotient_mk'.comp
    (((Trivial.homeomorphProd X G).symm.continuous.comp
      (continuous_subtype_val.prodMk hs)).congr fun _ => rfl), fun _ => rfl⟩⟩

/-- Isomorphism of framed local systems is an equivalence relation (reflexive, symmetric by the
standing check, transitive by composing homeomorphisms). -/
theorem flaggedIso_equivalence {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G]
    {X : Type} [TopologicalSpace X] (P : Subgroup G) (Y : Set X) :
    Equivalence (Flagged.Iso (G := G) (P := P) (Y := Y)) :=
  { refl := fun _ => ⟨Homeomorph.refl _, fun _ => rfl, fun _ _ => rfl, fun _ _ hp => hp⟩
    symm := flagged_iso_symm
    trans := fun ⟨f, hf1, hf2, hf3⟩ ⟨g, hg1, hg2, hg3⟩ =>
      ⟨f.trans g, fun p => (hg1 (f p)).trans (hf1 p), fun m p => by
        change g (f (m • p)) = m • g (f p)
        rw [hf2, hg2], fun y p hp => hg3 y (f p) (hf3 y p hp)⟩ }

/-- The punctured boundary of the marked square `Σ₂`: the boundary of the square without
its two marked points `(0, 0)` and `(1/2, 0)`, two open arcs. -/
abbrev twoArcs : Set Sq :=
  ((𝓡∂ 1).prod (𝓡∂ 1)).puncturedBoundary Sq twoMarkedPoints

/-- A point of the square lies on the punctured boundary of `Σ₂` when it lies on the
boundary of the square and is neither of the marked points `(0, 0)` and `(1/2, 0)`. -/
theorem mem_twoArcs {p : Sq} :
    p ∈ twoArcs ↔ ((p.1 = ⊥ ∨ p.1 = ⊤) ∨ (p.2 = ⊥ ∨ p.2 = ⊤)) ∧ p ≠ (⊥, ⊥) ∧ p ≠ (half, ⊥) := by
  change (p ∈ ((𝓡∂ 1).prod (𝓡∂ 1)).boundary Sq ∧
    p ∉ (twoMarkedPoints : Set Sq)) ↔ _
  rw [mem_boundary_square, Finset.mem_coe, mem_twoMarkedPoints, not_or]

/-- The bottom arc, between the two marked points, is one of the two arcs of the
punctured boundary of `Σ₂`. -/
theorem bottomArc_subset_twoArcs : bottomArc ⊆ twoArcs := by
  rintro ⟨a, b⟩ ⟨⟨h1, h2⟩, hb⟩
  have hb' : b = ⊥ := hb
  subst hb'
  exact mem_twoArcs.2 ⟨Or.inr (Or.inl rfl), fun h => h1.ne' (congrArg Prod.fst h),
    fun h => h2.ne (congrArg Prod.fst h)⟩

/-- The corner `(1, 1)` lies on the other arc of the punctured boundary of `Σ₂`. -/
theorem top_mem_twoArcs : ((⊤, ⊤) : Sq) ∈ twoArcs ∧ ((⊤, ⊤) : Sq) ∉ bottomArc := by
  have hbt : (⊥ : Icc (0 : ℝ) 1) ≠ ⊤ := bot_lt_top.ne
  refine ⟨mem_twoArcs.2 ⟨Or.inl (Or.inr rfl), fun h => hbt (congrArg Prod.fst h).symm,
    fun h => hbt (congrArg Prod.snd h).symm⟩, fun h => hbt ?_⟩
  exact (h.2 : (⊤ : Icc (0 : ℝ) 1) = ⊥).symm

/-- The bottom arc is open and closed in the punctured boundary of `Σ₂`: the two marked
points cut the boundary of the square into two separate arcs. -/
theorem isClopen_bottomArc : IsClopen (Subtype.val ⁻¹' bottomArc : Set twoArcs) := by
  have hhb : ⊥ < half := bot_lt_iff_ne_bot.2 half_ne_bot
  have hht : half < ⊤ := lt_top_iff_ne_top.2 half_ne_top
  constructor
  · have : (Subtype.val ⁻¹' bottomArc : Set twoArcs) = Subtype.val ⁻¹' (Icc ⊥ half ×ˢ {⊥}) := by
      ext ⟨⟨a, b⟩, hp⟩
      obtain ⟨-, hm1, hm2⟩ := mem_twoArcs.1 hp
      simp only [bottomArc, mem_preimage, mem_prod, mem_Ioo, mem_Icc, mem_singleton_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, rfl⟩; exact ⟨⟨h1.le, h2.le⟩, rfl⟩
      · rintro ⟨⟨h1, h2⟩, rfl⟩
        exact ⟨⟨lt_of_le_of_ne h1 fun h => hm1 (Prod.ext h.symm rfl),
          lt_of_le_of_ne h2 fun h => hm2 (Prod.ext h rfl)⟩, rfl⟩
    rw [this]
    exact (isClosed_Icc.prod isClosed_singleton).preimage continuous_subtype_val
  · have : (Subtype.val ⁻¹' bottomArc : Set twoArcs) =
        Subtype.val ⁻¹' (Ioo ⊥ half ×ˢ Iio half) := by
      ext ⟨⟨a, b⟩, hp⟩
      obtain ⟨hp, -, -⟩ := mem_twoArcs.1 hp
      simp only [bottomArc, mem_preimage, mem_prod, mem_Ioo, mem_Iio, mem_singleton_iff]
      constructor
      · rintro ⟨h, rfl⟩; exact ⟨h, hhb⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨⟨h1, h2⟩, ?_⟩
        rcases hp with (h | h) | (h | h)
        · exact absurd h h1.ne'
        · exact absurd h (h2.trans hht).ne
        · exact h
        · exact absurd h (h3.trans hht).ne
    rw [this]
    exact (isOpen_Ioo.prod isOpen_Iio).preimage continuous_subtype_val

/-- On `Σ₂`, the trivial `ℤ`-local system framed over the punctured boundary by the
constant class `[y, g]`. -/
def constFramed (P : Subgroup (Multiplicative ℤ)) (g : Multiplicative ℤ) :
    Flagged (Multiplicative ℤ) P twoArcs :=
  framedTrivialOf P _ (fun _ => g) continuous_const

open scoped Classical in
/-- On `Σ₂`, the trivial `ℤ`-local system framed over the punctured boundary by `[y, 1]`
on the bottom arc between the two marked points and by `[y, g]` on the other arc. -/
def arcFramed (P : Subgroup (Multiplicative ℤ)) (g : Multiplicative ℤ) :
    Flagged (Multiplicative ℤ) P twoArcs :=
  framedTrivialOf P _ (fun y => if (y : Sq) ∈ bottomArc then 1 else g)
    (Continuous.if (fun a ha => by
      have hcl : IsClopen {x : twoArcs | (x : Sq) ∈ bottomArc} := isClopen_bottomArc
      rw [hcl.frontier_eq] at ha
      exact ha.elim) continuous_const continuous_const)

/-- On `Σ₂`, for every `P` and `g`, the constant framing by `1` is isomorphic to the constant
framing by `g` (left multiplication by `g`). -/
theorem constFramed_iso (P : Subgroup (Multiplicative ℤ)) (g : Multiplicative ℤ) :
    (constFramed P 1).Iso (constFramed P g) := by
  let f := (Trivial.homeomorphProd Sq (Multiplicative ℤ)).trans
    (((Homeomorph.refl Sq).prodCongr (Homeomorph.mulLeft g)).trans
      (Trivial.homeomorphProd Sq (Multiplicative ℤ)).symm)
  refine ⟨f, fun _ => rfl, fun m p => ?_, fun y p hp => ?_⟩
  · change (⟨p.1, g * ((p.2 : Multiplicative ℤ) * m.unop)⟩ :
      TotalSpace (Multiplicative ℤ) (Trivial Sq (Multiplicative ℤ))) = ⟨p.1, g * p.2 * m.unop⟩
    rw [mul_assoc]
  · obtain ⟨a, b⟩ := p
    have ha : (y : Sq) = a := congrArg (quotientBundle.proj (trivialBundle _ Sq) P) hp
    subst ha
    have hb := (quotientBundle_mk_eq_iff P _ _ _).1 hp
    refine (quotientBundle_mk_eq_iff P _ _ _).2 ?_
    change g⁻¹ * (g * b) ∈ P
    rw [inv_mul_cancel_left]
    simpa using hb

/-- On `Σ₂`, if `g ∉ P` the constant framing by `1` is not isomorphic to the framing by `1` on
the bottom arc and `g` on the other: an equivariant homeomorphism over the connected square is
left multiplication by one constant `c`, and the two arcs would force `c ∈ P` and `g⁻¹ c ∈ P`. -/
theorem constFramed_not_iso_arcFramed (P : Subgroup (Multiplicative ℤ)) (g : Multiplicative ℤ)
    (hg : g ∉ P) : ¬ (constFramed P 1).Iso (arcFramed P g) := by
  rintro ⟨f, hproj, -, hflag⟩
  have hsnd : Continuous fun p : TotalSpace (Multiplicative ℤ) (Trivial Sq (Multiplicative ℤ)) =>
      (p.2 : Multiplicative ℤ) :=
    (continuous_snd.comp (Trivial.homeomorphProd Sq (Multiplicative ℤ)).continuous).congr
      fun _ => rfl
  have hsec : Continuous fun x : Sq =>
      (⟨x, 1⟩ : TotalSpace (Multiplicative ℤ) (Trivial Sq (Multiplicative ℤ))) :=
    ((Trivial.homeomorphProd Sq (Multiplicative ℤ)).symm.continuous.comp
      (continuous_id.prodMk continuous_const)).congr fun _ => rfl
  have hφ : Continuous fun x : Sq => ((f ⟨x, 1⟩).2 : Multiplicative ℤ) :=
    hsnd.comp (f.continuous.comp hsec)
  have hf : ∀ x : Sq, f ⟨x, 1⟩ = ⟨x, (f ⟨x, 1⟩).2⟩ := fun x => by
    have h := hproj ⟨x, 1⟩
    generalize f ⟨x, 1⟩ = p at h ⊢
    obtain ⟨a, b⟩ := p
    change a = x at h
    subst h
    rfl
  let q : Sq := (⟨1 / 4, by norm_num, by norm_num⟩, ⊥)
  have hq : q ∈ bottomArc := ⟨⟨bot_lt_iff_ne_bot.2 fun h => by
    have := congrArg Subtype.val h; norm_num at this,
    show (1 / 4 : ℝ) < 1 / 2 by norm_num⟩, rfl⟩
  have h1 := hflag ⟨q, bottomArc_subset_twoArcs hq⟩ ⟨q, 1⟩ rfl
  have h2 := hflag ⟨(⊤, ⊤), top_mem_twoArcs.1⟩ ⟨(⊤, ⊤), 1⟩ rfl
  dsimp only [arcFramed, framedTrivialOf] at h1 h2
  rw [if_pos hq] at h1
  rw [if_neg top_mem_twoArcs.2] at h2
  have e1 := (quotientBundle_mk_eq_iff P q 1 (f ⟨q, 1⟩).2).1
    (h1.trans (congrArg (Quotient.mk _) (hf q)))
  have e2 := (quotientBundle_mk_eq_iff P (⊤, ⊤) g (f ⟨(⊤, ⊤), 1⟩).2).1
    (h2.trans (congrArg (Quotient.mk _) (hf (⊤, ⊤))))
  rw [inv_one, one_mul] at e1
  have hc := PreconnectedSpace.constant inferInstance hφ (x := q) (y := (⊤, ⊤))
  rw [← hc] at e2
  have := P.mul_mem e2 (P.inv_mem e1)
  rw [mul_inv_cancel_right] at this
  exact hg (by simpa using P.inv_mem this)

/-- Test for `X_{G,Ŝ}`: `Ŝ = Σ₂` (the square with two marked points on its boundary, punctured
boundary two open arcs), `G = ℤ`, `B = 2ℤ`, so `L_B` has fibre `ℤ/2ℤ`. On the trivial local
system, framing both arcs by `[1]` and both by `[t]` give one point of `X_{G,Ŝ}` (left
multiplication by `t`); framing the bottom arc by `[1]` and the other by `[t]` gives another point
(not proved here: an isomorphism is multiplication by one `c ∈ ℤ` over the connected square, and
`c ∈ 2ℤ`, `c - 1 ∈ 2ℤ` cannot both hold). A collapsed `X_{G,Ŝ}` fails the second half; one framed
over the whole boundary does not contain these points. -/
theorem moduli_twoArcs :
    (Quot.mk _ (constFramed (Subgroup.zpowers (Multiplicative.ofAdd (2 : ℤ))) 1) :
        Flagged.moduli (Multiplicative ℤ) (Subgroup.zpowers (Multiplicative.ofAdd (2 : ℤ)))
          twoArcs) =
        Quot.mk _ (constFramed (Subgroup.zpowers (Multiplicative.ofAdd (2 : ℤ)))
          (Multiplicative.ofAdd 1)) ∧
      (Quot.mk _ (constFramed (Subgroup.zpowers (Multiplicative.ofAdd (2 : ℤ))) 1) :
        Flagged.moduli (Multiplicative ℤ) (Subgroup.zpowers (Multiplicative.ofAdd (2 : ℤ)))
          twoArcs) ≠
        Quot.mk _ (arcFramed (Subgroup.zpowers (Multiplicative.ofAdd (2 : ℤ)))
          (Multiplicative.ofAdd 1)) :=
  ⟨Quot.sound (constFramed_iso _ _), fun h => constFramed_not_iso_arcFramed _ _
    ofAdd_one_notMem_zpowers_two (((flaggedIso_equivalence _ _).eqvGen_iff).1
      (Quot.eqvGen_exact h))⟩

end MarkedDiscSanity

namespace GLocalSystem.Sanity

variable {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G]

variable {X : Type} [TopologicalSpace X]

/-- For every `G`-local system `L`, trivial or not, and every subgroup `P`, the projection
`L/P → X` is onto.
Catalogue: qt-def-associated-flag-bundle-l-b-and-principal-affine-bundle-l-a. -/
theorem quotientBundle_proj_surjective (L : GLocalSystem G X) (P : Subgroup G) :
    Function.Surjective (quotientBundle.proj L P) := fun x => by
  obtain ⟨p, hp⟩ := PrincipalBundle.surjective_proj L x
  exact ⟨Quotient.mk _ p, hp⟩

/-- Two points `p · g`, `p · g'` of a local system have the same class in `L/P` exactly
when `g⁻¹ g' ∈ P`. -/
theorem mk_smul_eq_mk_smul_iff (L : GLocalSystem G X) (P : Subgroup G) (p : L.E) (g g' : G) :
    (Quotient.mk _ (op g • p) : L.quotientBundle P) = Quotient.mk _ (op g' • p) ↔
      g⁻¹ * g' ∈ P := by
  rw [Quotient.eq]
  constructor
  · rintro ⟨m, hm⟩
    have h1 : op (g' * (m : Gᵐᵒᵖ).unop * g⁻¹) • p = p := by
      have h2 : (m : Gᵐᵒᵖ) • op g' • p = op g • p := hm
      rw [op_mul, op_mul, mul_smul, mul_smul, op_unop, h2, smul_smul, ← op_mul, mul_inv_cancel,
        op_one, one_smul]
    have h3 := PrincipalBundle.eq_one_of_smul_eq L h1
    have h4 : g⁻¹ * g' = ((m : Gᵐᵒᵖ).unop)⁻¹ := by
      rw [eq_inv_iff_mul_eq_one, mul_assoc, ← mul_right_inj g, ← mul_assoc, ← mul_assoc,
        mul_inv_cancel, one_mul, mul_one, ← mul_inv_eq_one]
      exact h3
    rw [h4]
    exact P.inv_mem m.2
  · intro h
    refine ⟨⟨op (g'⁻¹ * g), show g'⁻¹ * g ∈ P by simpa using P.inv_mem h⟩, ?_⟩
    show op (g'⁻¹ * g) • op g' • p = op g • p
    rw [smul_smul, ← op_mul, mul_inv_cancel_left]

/-- The fibres of `L/P → X` are copies of `G/P` for every local system, trivial or not: for a
point `p` of `L`, the map `g P ↦ [p · g]` is a bijection from `G ⧸ P` onto the fibre of `L/P`
over the point of `X` under `p`.
Catalogue: qt-def-associated-flag-bundle-l-b-and-principal-affine-bundle-l-a. -/
theorem quotientBundle_proj_fibre (L : GLocalSystem G X) (P : Subgroup G) (p : L.E) :
    ∃ φ : G ⧸ P ≃ {z : L.quotientBundle P // quotientBundle.proj L P z = L.proj p},
      ∀ g : G, (φ (g : G ⧸ P) : L.quotientBundle P) = Quotient.mk _ (op g • p) := by
  let f : G ⧸ P → {z : L.quotientBundle P // quotientBundle.proj L P z = L.proj p} :=
    fun c => Quotient.liftOn' c
      (fun g => (⟨Quotient.mk _ (op g • p), L.proj_smul (op g) p⟩ :
        {z : L.quotientBundle P // quotientBundle.proj L P z = L.proj p}))
      (fun g g' h => Subtype.ext
        ((mk_smul_eq_mk_smul_iff L P p g g').2 (QuotientGroup.leftRel_apply.1 h)))
  have hf : Function.Bijective f := by
    constructor
    · intro c c'
      induction c using QuotientGroup.induction_on with | H g => ?_
      induction c' using QuotientGroup.induction_on with | H g' => ?_
      intro h
      exact QuotientGroup.eq.2 ((mk_smul_eq_mk_smul_iff L P p g g').1 (congrArg Subtype.val h))
    · rintro ⟨z, hz⟩
      induction z using Quotient.inductionOn with | h q => ?_
      obtain ⟨g, hg⟩ := PrincipalBundle.exists_smul_eq L (p := p) (q := q) hz.symm
      exact ⟨(g : G ⧸ P), Subtype.ext (congrArg (Quotient.mk _) hg)⟩
  exact ⟨Equiv.ofBijective f hf, fun g => rfl⟩

/-- The count of a fibre: for every local system, trivial or not, the fibre of `L/P → X` over any
point of `X` has as many points as `G/P`, the index of `P` in `G` (both are `0` when infinite).
Catalogue: qt-def-associated-flag-bundle-l-b-and-principal-affine-bundle-l-a. -/
theorem card_fibre_quotientBundle_proj (L : GLocalSystem G X) (P : Subgroup G) (x : X) :
    Nat.card {z : L.quotientBundle P // quotientBundle.proj L P z = x} = P.index := by
  obtain ⟨p, rfl⟩ := PrincipalBundle.surjective_proj L x
  obtain ⟨φ, -⟩ := quotientBundle_proj_fibre L P p
  rw [← Nat.card_congr φ, Subgroup.index_eq_card]

/-- The page's two descriptions of the flag bundle agree, `L ×_G (G/P) = L/P`: the bundle
associated to `L` with fibre `G ⧸ P` (pairs `(p, c)` modulo `(p · g, g⁻¹ c) ∼ (p, c)`) is
homeomorphic to `L/P` by `[p, g P] ↦ [p · g]`, compatibly with the projections to `X`.
Catalogue: qt-def-associated-flag-bundle-l-b-and-principal-affine-bundle-l-a. -/
theorem associated_homeomorph_quotientBundle (L : GLocalSystem G X) (P : Subgroup G) :
    ∃ φ : L.Associated (G ⧸ P) ≃ₜ L.quotientBundle P,
      (∀ (p : L.E) (g : G), φ (PrincipalBundle.Associated.mk L (p, (g : G ⧸ P))) =
        Quotient.mk _ (op g • p)) ∧
      ∀ z, quotientBundle.proj L P (φ z) = PrincipalBundle.Associated.proj z := by
  have : DiscreteTopology (G ⧸ P) := QuotientGroup.discreteTopology (isOpen_discrete _)
  -- the map on pairs
  let F : L.E × G ⧸ P → L.quotientBundle P := fun x =>
    Quotient.liftOn' x.2 (fun g => (Quotient.mk _ (op g • x.1) : L.quotientBundle P))
      (fun g g' h => (mk_smul_eq_mk_smul_iff L P x.1 g g').2 (QuotientGroup.leftRel_apply.1 h))
  have hF : ∀ (p : L.E) (g : G), F (p, (g : G ⧸ P)) = Quotient.mk _ (op g • p) := fun _ _ => rfl
  have hFc : Continuous F := by
    refine continuous_prod_of_discrete_right.2 fun c => ?_
    induction c using QuotientGroup.induction_on with | H g => ?_
    exact continuous_quotient_mk'.comp (continuous_const_smul (op g))
  have hFrel : ∀ x y, L.AssociatedRel (G ⧸ P) x y → F x = F y := by
    rintro ⟨p, c⟩ _ ⟨g, rfl⟩
    induction c using QuotientGroup.induction_on with | H a => ?_
    show F (p, (a : G ⧸ P)) = F (op g • p, ((g⁻¹ * a : G) : G ⧸ P))
    rw [hF, hF, smul_smul, ← op_mul, mul_inv_cancel_left]
  -- the inverse on points of `L`
  let K : L.E → L.Associated (G ⧸ P) := fun p =>
    PrincipalBundle.Associated.mk L (p, ((1 : G) : G ⧸ P))
  have hKc : Continuous K := continuous_quot_mk.comp (continuous_id.prodMk continuous_const)
  have hmk : ∀ (p : L.E) (g : G), PrincipalBundle.Associated.mk L (op g • p, ((1 : G) : G ⧸ P)) =
      PrincipalBundle.Associated.mk L (p, (g : G ⧸ P)) := fun p g =>
    (Quot.sound (⟨g, by
      show (op g • p, ((1 : G) : G ⧸ P)) = (op g • p, ((g⁻¹ * g : G) : G ⧸ P))
      rw [inv_mul_cancel]⟩ : L.AssociatedRel (G ⧸ P) (p, (g : G ⧸ P))
        (op g • p, ((1 : G) : G ⧸ P)))).symm
  have hKrel : ∀ a b : L.E, MulAction.orbitRel P.op L.E a b → K a = K b := by
    rintro a b ⟨m, rfl⟩
    show PrincipalBundle.Associated.mk L (op (m : Gᵐᵒᵖ).unop • b, ((1 : G) : G ⧸ P)) = _
    rw [hmk]
    exact congrArg (fun c => PrincipalBundle.Associated.mk L (b, c))
      (QuotientGroup.eq.2 (by
        rw [mul_one]
        exact P.inv_mem m.2))
  refine ⟨{ toFun := Quot.lift F hFrel
            invFun := Quotient.lift K hKrel
            left_inv := ?_
            right_inv := ?_
            continuous_toFun := continuous_quot_lift _ hFc
            continuous_invFun := hKc.quotient_lift _ }, fun p g => hF p g, ?_⟩
  · rintro ⟨⟨p, c⟩⟩
    induction c using QuotientGroup.induction_on with | H g => ?_
    exact hmk p g
  · intro z
    induction z using Quotient.inductionOn with | h p => ?_
    show F (p, ((1 : G) : G ⧸ P)) = Quotient.mk _ p
    rw [hF, op_one, one_smul]
  · rintro ⟨⟨p, c⟩⟩
    induction c using QuotientGroup.induction_on with | H g => ?_
    exact L.proj_smul (op g) p

/-- `L/P → X` is a locally trivial bundle with the discrete fibre `G ⧸ P`, so a covering map, for
every local system `L`, trivial or not.
Catalogue: qt-def-associated-flag-bundle-l-b-and-principal-affine-bundle-l-a. -/
theorem isCoveringMap_quotientBundle_proj (L : GLocalSystem G X) (P : Subgroup G) :
    IsCoveringMap (quotientBundle.proj L P) := by
  have : DiscreteTopology (G ⧸ P) := QuotientGroup.discreteTopology (isOpen_discrete _)
  have : ContinuousSMul G (G ⧸ P) := ⟨continuous_of_discreteTopology⟩
  obtain ⟨φ, -, hφ⟩ := associated_homeomorph_quotientBundle L P
  have hproj : PrincipalBundle.Associated.proj ∘ φ.symm = quotientBundle.proj L P :=
    funext fun z => by rw [Function.comp_apply, ← hφ, φ.apply_symm_apply]
  have key : ∀ b : X, ∃ t : Trivialization (G ⧸ P) (quotientBundle.proj L P), b ∈ t.baseSet := by
    intro b
    obtain ⟨e, hb, he⟩ := L.exists_trivialization b
    let T := (PrincipalBundle.Associated.trivialization (F := G ⧸ P) e he).compHomeomorph φ.symm
    exact ⟨{ toOpenPartialHomeomorph := T.toOpenPartialHomeomorph
             baseSet := T.baseSet
             open_baseSet := T.open_baseSet
             source_eq := hproj ▸ T.source_eq
             target_eq := T.target_eq
             proj_toFun := fun z hz => (T.proj_toFun z hz).trans (congrFun hproj z) }, hb⟩
  exact IsCoveringMap.mk _ (fun _ => G ⧸ P) (fun b => (key b).choose) fun b => (key b).choose_spec

/-- Flatness, for every local system, trivial or not: two flat sections of `L/P` over a connected
piece `Y` of `X` that agree at one point of `Y` agree on all of `Y` (parallel transport is
unique). -/
theorem flatSection_eq_of_apply_eq (L : GLocalSystem G X) (P : Subgroup G) (Y : Set X)
    [PreconnectedSpace Y] (β β' : L.FlatSection P Y) (y₀ : Y) (h₀ : β.1 y₀ = β'.1 y₀) :
    β = β' :=
  Subtype.ext ((isCoveringMap_quotientBundle_proj L P).eq_of_comp_eq β.2.1 β'.2.1
    (funext fun y => (β.2.2 y).trans (β'.2.2 y).symm) y₀ h₀)

/-- Case (ii) of the page, for every local system, trivial or not: over a piece `Y` of `X` that
is simply connected and locally path connected, such as an arc of the punctured boundary, a flat
section of `L/P` and a flag over a chosen point `y₀` of `Y` determine one another, and the flag
is subject to no condition: evaluation at `y₀` is a bijection from the flat sections over `Y`
onto the fibre of `L/P` over `y₀`. -/
theorem flatSection_eval_bijective_of_simplyConnected (L : GLocalSystem G X) (P : Subgroup G)
    (Y : Set X) [SimplyConnectedSpace Y] [LocallyPathConnectedSpace Y] (y₀ : Y) :
    Function.Bijective fun β : L.FlatSection P Y =>
      (⟨β.1 y₀, β.2.2 y₀⟩ : {z : L.quotientBundle P // quotientBundle.proj L P z = y₀}) := by
  have cov := isCoveringMap_quotientBundle_proj L P
  constructor
  · intro β β' h
    exact flatSection_eq_of_apply_eq L P Y β β' y₀ (congrArg Subtype.val h)
  · rintro ⟨z, hz⟩
    obtain ⟨F, ⟨hF0, hF⟩, -⟩ := cov.existsUnique_continuousMap_lifts
      (⟨Subtype.val, continuous_subtype_val⟩ : C(Y, X)) y₀ z hz
    exact ⟨⟨F, F.continuous, fun y => congrFun hF y⟩, Subtype.ext hF0⟩

/-- The number of flat sections over an arc: for every local system `L` on `X`, trivial or not,
and every piece `Y` of `X` that is simply connected and locally path connected and has a point,
the flat sections of `L/P` over `Y` are as many as the cosets of `P` in `G`, the index of `P`
(both are `0` when infinite). -/
theorem card_flatSection_of_simplyConnected (L : GLocalSystem G X) (P : Subgroup G) (Y : Set X)
    [SimplyConnectedSpace Y] [LocallyPathConnectedSpace Y] (y₀ : Y) :
    Nat.card (L.FlatSection P Y) = P.index := by
  rw [← card_fibre_quotientBundle_proj L P (y₀ : X)]
  exact Nat.card_congr
    (Equiv.ofBijective _ (flatSection_eval_bijective_of_simplyConnected L P Y y₀))

/-- Case (i) of the page, for every local system, trivial or not: over a piece `Y` of `X` that is
path connected and locally path connected, such as a boundary circle without marked points, the
flags over a chosen point `y₀` of `Y` through which a flat section of `L/P` over `Y` passes are
the flags fixed by the monodromy of `L` around the loops of `Y`: parallel transport of the flag
`z` along every loop `ℓ` of `Y` based at `y₀`, that is every lift `Γ` of `ℓ` to `L/P` that starts
at `z`, returns to `z`. -/
theorem exists_flatSection_apply_eq_iff (L : GLocalSystem G X) (P : Subgroup G) (Y : Set X)
    [PathConnectedSpace Y] [LocallyPathConnectedSpace Y] (y₀ : Y) (z : L.quotientBundle P) :
    (∃ β : L.FlatSection P Y, β.1 y₀ = z) ↔
      quotientBundle.proj L P z = y₀ ∧
        ∀ (ℓ : C(unitInterval, Y)) (Γ : C(unitInterval, L.quotientBundle P)),
          ℓ 0 = y₀ → ℓ 1 = y₀ → Γ 0 = z → (∀ t, quotientBundle.proj L P (Γ t) = ℓ t) → Γ 1 = z := by
  have cov := isCoveringMap_quotientBundle_proj L P
  constructor
  · rintro ⟨β, rfl⟩
    refine ⟨β.2.2 y₀, fun ℓ Γ h0 h1 hΓ0 hΓ => ?_⟩
    have key : (Γ : unitInterval → L.quotientBundle P) = β.1 ∘ ℓ :=
      cov.eq_of_comp_eq Γ.continuous (β.2.1.comp ℓ.continuous)
        (funext fun t => (hΓ t).trans (β.2.2 (ℓ t)).symm) 0 (by
          rw [hΓ0, Function.comp_apply, h0])
    rw [key, Function.comp_apply, h1]
  · rintro ⟨hz, hloop⟩
    let f : C(Y, X) := ⟨Subtype.val, continuous_subtype_val⟩
    obtain ⟨F, ⟨hF0, hF⟩, -⟩ := cov.isLocalHomeomorph.existsUnique_continuousMap_lifts f y₀ z hz
      (fun γ hγ => by
        obtain ⟨Γ, hΓ, hΓ0⟩ := cov.exists_path_lifts (f.comp γ) z (by
          rw [ContinuousMap.comp_apply, hγ]; exact hz.symm)
        exact ⟨Γ, hΓ0, hΓ⟩)
      (fun γ γ' Γ Γ' hγ hγ' hΓ0 hΓ'0 hΓ hΓ' h1 => by
        -- the lift `Δ` of `γ'` run backwards that starts where `Γ` ends
        let pγ : Path y₀ (γ 1) := ⟨γ, hγ, rfl⟩
        let pγ' : Path y₀ (γ 1) := ⟨γ', hγ', h1.symm⟩
        have hΔ0 : (f.comp (pγ'.symm : C(unitInterval, Y))) 0 = quotientBundle.proj L P (Γ 1) := by
          rw [ContinuousMap.comp_apply]
          simp only [ContinuousMap.coe_coe, Path.source]
          exact (congrFun hΓ 1).symm
        obtain ⟨Δ, hΔ, hΔ0'⟩ :=
          cov.exists_path_lifts (f.comp (pγ'.symm : C(unitInterval, Y))) (Γ 1) hΔ0
        let pΓ : Path z (Γ 1) := ⟨Γ, hΓ0, rfl⟩
        let pΔ : Path (Γ 1) (Δ 1) := ⟨Δ, hΔ0', rfl⟩
        -- `Γ` followed by `Δ` lifts the loop `γ` followed by `γ'` backwards, so it ends at `z`
        have hend : Δ 1 = z := by
          have := hloop (pγ.trans pγ'.symm : C(unitInterval, Y))
            (pΓ.trans pΔ : C(unitInterval, L.quotientBundle P))
            (by simp) (by simp) (by simp) (fun t => by
              simp only [ContinuousMap.coe_coe, Path.trans_apply]
              split_ifs with ht
              · exact congrFun hΓ _
              · exact congrFun hΔ _)
          simpa using this
        -- `Δ` backwards is the lift of `γ'` that starts at `z`
        have key : (Γ' : unitInterval → L.quotientBundle P) =
            (pΔ.symm : unitInterval → L.quotientBundle P) :=
          cov.eq_of_comp_eq Γ'.continuous pΔ.symm.continuous (funext fun t => by
            have h1 := congrFun hΓ' t
            have h2 := congrFun hΔ (unitInterval.symm t)
            simp only [Function.comp_apply, ContinuousMap.comp_apply, ContinuousMap.coe_coe,
              Path.symm_apply, unitInterval.symm_symm] at h1 h2 ⊢
            rw [h1]
            exact h2.symm) 0 (by
            rw [hΓ'0]
            simp [hend])
        rw [key]
        simp)
    exact ⟨⟨F, F.continuous, fun y => congrFun hF y⟩, hF0⟩

/-- The `ℤ`-local system `ℝ → ℝ/ℤ` on the circle; the integer `n` acts on the line by
`t ↦ t + n`. Its total space is the connected line, so it is not the trivial local system. -/
abbrev lineSystem : GLocalSystem (Multiplicative ℤ) UnitAddCircle := PrincipalBundle.realLine

/-- The number of cosets of `2ℤ` in `ℤ` (written multiplicatively) is two. -/
theorem card_quotient_zpowers_two :
    Nat.card (Multiplicative ℤ ⧸ Subgroup.zpowers (Multiplicative.ofAdd (2 : ℤ))) = 2 := by
  have h : Subgroup.zpowers (Multiplicative.ofAdd (2 : ℤ)) =
      AddSubgroup.toSubgroup (AddSubgroup.zmultiples (2 : ℤ)) := by
    ext z
    rw [Subgroup.mem_zpowers_iff]
    show _ ↔ Multiplicative.toAdd z ∈ AddSubgroup.zmultiples (2 : ℤ)
    rw [AddSubgroup.mem_zmultiples_iff]
    exact ⟨fun ⟨k, hk⟩ => ⟨k, by rw [← hk, toAdd_zpow, toAdd_ofAdd]⟩,
      fun ⟨k, hk⟩ => ⟨k, by rw [← ofAdd_zsmul, hk, ofAdd_toAdd]⟩⟩
  rw [← Subgroup.index_eq_card, h, AddSubgroup.index_toSubgroup, Int.index_zmultiples]
  rfl

/-- A local system that is not trivial: `L = lineSystem` (`ℝ → ℝ/ℤ` with `ℤ` translating) and
`P = 2ℤ`. Then `L/P` is the connected double cover of the circle: its total space is connected
and every fibre of its projection has exactly two points.
Catalogue: qt-def-associated-flag-bundle-l-b-and-principal-affine-bundle-l-a. -/
theorem quotientBundle_lineSystem :
    ConnectedSpace (lineSystem.quotientBundle (Subgroup.zpowers (Multiplicative.ofAdd (2 : ℤ)))) ∧
      ∀ x : UnitAddCircle, Nat.card {z : lineSystem.quotientBundle
        (Subgroup.zpowers (Multiplicative.ofAdd (2 : ℤ))) //
          quotientBundle.proj lineSystem (Subgroup.zpowers (Multiplicative.ofAdd (2 : ℤ))) z = x}
            = 2 := by
  constructor
  · have : ConnectedSpace lineSystem.E := inferInstanceAs (ConnectedSpace ℝ)
    exact Quotient.instConnectedSpace
  · intro x
    rw [card_fibre_quotientBundle_proj, Subgroup.index_eq_card, card_quotient_zpowers_two]

/-- A point of the total space of `lineSystem`, read as a real number. -/
def lineCoord (t : lineSystem.E) : ℝ := t

/-- A real number, read as a point of the total space of `lineSystem`. -/
def linePoint (t : ℝ) : lineSystem.E := t

/-- Values on the double cover `L/P`, `L = lineSystem`, `P = 2ℤ`: the class of the point `t` of
the line lies over `t mod 1`; the classes of `t` and `t + 1` are different points of `L/P` (the
two points of that fibre), and `t + 2` gives the class of `t` again.
Catalogue: qt-def-associated-flag-bundle-l-b-and-principal-affine-bundle-l-a. -/
theorem quotientBundle_proj_lineSystem_values (t : ℝ) :
    quotientBundle.proj lineSystem (Subgroup.zpowers (Multiplicative.ofAdd (2 : ℤ)))
        (Quotient.mk _ (linePoint t)) = (t : UnitAddCircle) ∧
      quotientBundle.proj lineSystem (Subgroup.zpowers (Multiplicative.ofAdd (2 : ℤ)))
        (Quotient.mk _ (linePoint (t + 1))) = (t : UnitAddCircle) ∧
      (Quotient.mk _ (linePoint (t + 1)) : lineSystem.quotientBundle
        (Subgroup.zpowers (Multiplicative.ofAdd (2 : ℤ)))) ≠ Quotient.mk _ (linePoint t) ∧
      (Quotient.mk _ (linePoint (t + 2)) : lineSystem.quotientBundle
        (Subgroup.zpowers (Multiplicative.ofAdd (2 : ℤ)))) = Quotient.mk _ (linePoint t) := by
  have hsm : ∀ n : ℤ, op (Multiplicative.ofAdd n) • linePoint t = linePoint (t + n) :=
    fun _ => rfl
  have key := fun n : ℤ => mk_smul_eq_mk_smul_iff lineSystem
    (Subgroup.zpowers (Multiplicative.ofAdd (2 : ℤ))) (linePoint t) 1 (Multiplicative.ofAdd n)
  simp only [op_one, one_smul, inv_one, one_mul, hsm] at key
  refine ⟨rfl, AddCircle.coe_add_period (1 : ℝ) t, fun h => ?_, ?_⟩
  · refine ofAdd_one_notMem_zpowers_two ((key 1).1 ?_)
    rw [Int.cast_one]
    exact h.symm
  · have h2 := (key 2).2 (Subgroup.mem_zpowers _)
    rw [Int.cast_ofNat] at h2
    exact h2.symm

/-- The double cover `L/P` of the circle, for `L = lineSystem` and `P = 2ℤ`, has no flat section
over the whole circle, while over the trivial local system every `L/P` has the constant flat
sections (`flatSection_eval_bijective`): a flat section would give a continuous function
`t ↦ s(t) - t` from the line to `ℝ/2ℤ` with the two values `0` and `1`, hence constant, whereas it
changes by `1` when `t` goes once around the circle.
Catalogue: qt-def-framed-g-local-system-on-a-marked-surface-via-a-flat-section. -/
theorem isEmpty_flatSection_lineSystem :
    IsEmpty (lineSystem.FlatSection (Subgroup.zpowers (Multiplicative.ofAdd (2 : ℤ)))
      Set.univ) := by
  constructor
  rintro ⟨β, hβc, hβ⟩
  -- the coordinate `[t] ↦ t mod 2` on `L/P`
  have hw : ∀ a b : lineSystem.E,
      MulAction.orbitRel (Subgroup.zpowers (Multiplicative.ofAdd (2 : ℤ))).op lineSystem.E a b →
        (lineCoord a : AddCircle (2 : ℝ)) = (lineCoord b : AddCircle (2 : ℝ)) := by
    rintro a b ⟨m, rfl⟩
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1
      (show (m : (Multiplicative ℤ)ᵐᵒᵖ).unop ∈ Subgroup.zpowers (Multiplicative.ofAdd (2 : ℤ))
        from m.2)
    have hk2 : Multiplicative.toAdd (m : (Multiplicative ℤ)ᵐᵒᵖ).unop = k * 2 := by
      rw [← hk, toAdd_zpow, toAdd_ofAdd, smul_eq_mul]
    have hsm : lineCoord (m • b) =
        lineCoord b + ((Multiplicative.toAdd (m : (Multiplicative ℤ)ᵐᵒᵖ).unop : ℤ) : ℝ) := rfl
    rw [hsm, hk2, QuotientAddGroup.eq]
    exact AddSubgroup.mem_zmultiples_iff.2 ⟨-k, by push_cast; ring⟩
  let w : lineSystem.quotientBundle (Subgroup.zpowers (Multiplicative.ofAdd (2 : ℤ))) →
      AddCircle (2 : ℝ) :=
    Quotient.lift (fun t : lineSystem.E => (lineCoord t : AddCircle (2 : ℝ))) hw
  have hwc : Continuous w :=
    Continuous.quotient_lift
      ((QuotientAddGroup.continuous_mk (N := AddSubgroup.zmultiples (2 : ℝ))).comp
        (continuous_id : Continuous fun t : ℝ => t)) hw
  let pt : ℝ → (Set.univ : Set UnitAddCircle) := fun t => ⟨(t : UnitAddCircle), Set.mem_univ _⟩
  have hpt : Continuous pt :=
    (QuotientAddGroup.continuous_mk (N := AddSubgroup.zmultiples (1 : ℝ))).subtype_mk _
  let f : ℝ → AddCircle (2 : ℝ) := fun t => w (β (pt t)) - (t : AddCircle (2 : ℝ))
  have hf : Continuous f := (hwc.comp (hβc.comp hpt)).sub
    (QuotientAddGroup.continuous_mk (N := AddSubgroup.zmultiples (2 : ℝ)))
  have hval : ∀ t, f t = 0 ∨ f t = ((1 : ℝ) : AddCircle (2 : ℝ)) := by
    intro t
    obtain ⟨p, hp⟩ := Quotient.exists_rep (β (pt t))
    have h1 : (lineCoord p : UnitAddCircle) = (t : UnitAddCircle) := by
      have := hβ (pt t)
      rw [← hp] at this
      exact this
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 h1)
    have hn' : lineCoord p = t - n := by
      have : (n : ℝ) = -lineCoord p + t := by simpa using hn
      rw [this]; ring
    have hft : f t = ((-n : ℤ) : ℝ) := by
      show w (β (pt t)) - (t : AddCircle (2 : ℝ)) = _
      rw [← hp]
      show (lineCoord p : AddCircle (2 : ℝ)) - (t : AddCircle (2 : ℝ)) = _
      rw [hn', ← AddCircle.coe_sub]
      congr 1
      push_cast; ring
    rcases Int.even_or_odd' (-n) with ⟨k, hk | hk⟩
    · left
      rw [hft, hk]
      exact (QuotientAddGroup.eq_zero_iff _).2
        (AddSubgroup.mem_zmultiples_iff.2 ⟨k, by push_cast; ring⟩)
    · right
      rw [hft, hk, QuotientAddGroup.eq]
      exact AddSubgroup.mem_zmultiples_iff.2 ⟨-k, by push_cast; ring⟩
  have hone : ((1 : ℝ) : AddCircle (2 : ℝ)) ≠ 0 := by
    intro h
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 ((QuotientAddGroup.eq_zero_iff _).1 h)
    have h2 : (n : ℝ) * 2 = 1 := by simpa using hn
    have h3 : n * 2 = 1 := by exact_mod_cast h2
    omega
  have hshift : ∀ t, f (t + 1) = f t - ((1 : ℝ) : AddCircle (2 : ℝ)) := by
    intro t
    have hpt1 : pt (t + 1) = pt t := Subtype.ext (AddCircle.coe_add_period (1 : ℝ) t)
    show w (β (pt (t + 1))) - ((t + 1 : ℝ) : AddCircle (2 : ℝ)) =
      w (β (pt t)) - (t : AddCircle (2 : ℝ)) - ((1 : ℝ) : AddCircle (2 : ℝ))
    rw [hpt1, AddCircle.coe_add, sub_add_eq_sub_sub]
  have hclopen : IsClopen (f ⁻¹' {0}) := by
    refine ⟨isClosed_singleton.preimage hf, ?_⟩
    have hcompl : (f ⁻¹' {0})ᶜ = f ⁻¹' {((1 : ℝ) : AddCircle (2 : ℝ))} := by
      ext t
      constructor
      · intro ht
        exact (hval t).resolve_left ht
      · intro ht h0
        exact hone (ht.symm.trans h0)
    rw [← isClosed_compl_iff, hcompl]
    exact isClosed_singleton.preimage hf
  rcases isClopen_iff.1 hclopen with h | h
  · have hmem : ∀ t : ℝ, f t ≠ 0 := fun t ht =>
      (h ▸ (show t ∈ f ⁻¹' {0} from ht) : t ∈ (∅ : Set ℝ))
    have h0 : f 0 = ((1 : ℝ) : AddCircle (2 : ℝ)) := (hval 0).resolve_left (hmem 0)
    have h1 : f (0 + 1) = ((1 : ℝ) : AddCircle (2 : ℝ)) := (hval (0 + 1)).resolve_left (hmem _)
    rw [hshift, h0, sub_self] at h1
    exact hone h1.symm
  · have hmem : ∀ t : ℝ, f t = 0 := fun t => (h ▸ Set.mem_univ t : t ∈ f ⁻¹' {0})
    have h1 : f (0 + 1) = 0 := hmem _
    rw [hshift, hmem 0, zero_sub, neg_eq_zero] at h1
    exact hone h1

/-- A loop whose monodromy fixes no flag carries no framing: the `ℤ`-local system `ℝ → ℝ/ℤ` of
the circle has the generator as monodromy, which exchanges the two cosets of `P = 2ℤ`, and no
framed local system over the whole circle has it as its local system. -/
theorem flagged_toGLocalSystem_ne_lineSystem
    (F : Flagged (Multiplicative ℤ) (Subgroup.zpowers (Multiplicative.ofAdd (2 : ℤ)))
      (Set.univ : Set UnitAddCircle)) : F.toGLocalSystem ≠ lineSystem := by
  obtain ⟨L, s⟩ := F
  rintro rfl
  exact isEmpty_flatSection_lineSystem.false s

/-- A loop with monodromy carries a framing when the monodromy fixes a flag: for `P` the whole
group `ℤ` each fibre of `L/P` is one flag, fixed by the monodromy, and the `ℤ`-local system
`ℝ → ℝ/ℤ` of the circle, which is not trivial, has a framing over the whole circle: the flag over
the class of `t` is the class of `t`. -/
theorem exists_flagged_lineSystem_top :
    ∃ F : Flagged (Multiplicative ℤ) (⊤ : Subgroup (Multiplicative ℤ))
      (Set.univ : Set UnitAddCircle), F.toGLocalSystem = lineSystem := by
  have hrel : ∀ a b : ℝ, QuotientAddGroup.leftRel (AddSubgroup.zmultiples (1 : ℝ)) a b →
      (Quotient.mk _ (linePoint a) : lineSystem.quotientBundle ⊤) =
        Quotient.mk _ (linePoint b) := by
    intro a b h
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.leftRel_apply.1 h)
    refine Quotient.sound ⟨⟨op (Multiplicative.ofAdd (-n)), Subgroup.mem_top _⟩, ?_⟩
    change linePoint (b + ((-n : ℤ) : ℝ)) = linePoint a
    congr 1
    have : (n : ℝ) = -a + b := by simpa using hn
    push_cast
    rw [this]; ring
  let σ : UnitAddCircle → lineSystem.quotientBundle ⊤ :=
    Quotient.lift (fun t : ℝ => (Quotient.mk _ (linePoint t) : lineSystem.quotientBundle ⊤)) hrel
  have hσ : Continuous σ := Continuous.quotient_lift
    (continuous_quotient_mk' (X := lineSystem.E)
      (s := MulAction.orbitRel (⊤ : Subgroup (Multiplicative ℤ)).op lineSystem.E)) hrel
  refine ⟨⟨lineSystem, ⟨fun y => σ y.1, hσ.comp continuous_subtype_val, ?_⟩⟩, rfl⟩
  rintro ⟨y, hy⟩
  induction y using QuotientAddGroup.induction_on with
  | H t => rfl

instance : LocallyPathConnectedSpace (Set.univ : Set UnitAddCircle) :=
  haveI : LocallyPathConnectedSpace UnitAddCircle :=
    (QuotientAddGroup.isOpenQuotientMap_mk (G := ℝ)
      (N := AddSubgroup.zmultiples (1 : ℝ))).isQuotientMap.locallyPathConnectedSpace
  isOpen_univ.locallyPathConnectedSpace

instance : PathConnectedSpace (Set.univ : Set UnitAddCircle) :=
  isPathConnected_iff_pathConnectedSpace.1 isPathConnected_univ

/-- Case (i) on a circle with monodromy: on the `ℤ`-local system `ℝ → ℝ/ℤ` of the circle and
for `P = 2ℤ`, the loop `t ↦ [t]` once around the circle lifts to the path `t ↦ [t]` of `L/P`,
which starts at the flag `[0]` over the base point and ends at the other flag `[1]` over it: the
monodromy moves the flag `[0]`, and no flat section of `L/P` over the circle passes through
it. -/
theorem not_exists_flatSection_lineSystem_apply :
    ¬ ∃ β : lineSystem.FlatSection (Subgroup.zpowers (Multiplicative.ofAdd (2 : ℤ))) Set.univ,
      β.1 ⟨((0 : ℝ) : UnitAddCircle), Set.mem_univ _⟩ = Quotient.mk _ (linePoint 0) := by
  intro h
  have h' := ((exists_flatSection_apply_eq_iff lineSystem _ Set.univ
    ⟨((0 : ℝ) : UnitAddCircle), Set.mem_univ _⟩ _).1 h).2
  let ℓ : C(unitInterval, (Set.univ : Set UnitAddCircle)) :=
    ⟨fun t => ⟨((t : ℝ) : UnitAddCircle), Set.mem_univ _⟩,
      ((QuotientAddGroup.continuous_mk (N := AddSubgroup.zmultiples (1 : ℝ))).comp
        continuous_subtype_val).subtype_mk _⟩
  let Γ : C(unitInterval,
      lineSystem.quotientBundle (Subgroup.zpowers (Multiplicative.ofAdd (2 : ℤ)))) :=
    ⟨fun t => Quotient.mk _ (linePoint (t : ℝ)),
      (continuous_quotient_mk' (X := lineSystem.E)).comp
        (continuous_subtype_val : Continuous fun t : unitInterval => (t : ℝ))⟩
  have h1 : (Quotient.mk _ (linePoint 1) : lineSystem.quotientBundle
      (Subgroup.zpowers (Multiplicative.ofAdd (2 : ℤ)))) = Quotient.mk _ (linePoint 0) :=
    h' ℓ Γ rfl (Subtype.ext (by
      change ((1 : ℝ) : UnitAddCircle) = ((0 : ℝ) : UnitAddCircle)
      exact (AddCircle.coe_period (1 : ℝ)).trans (QuotientAddGroup.mk_zero _).symm)) rfl
      (fun _ => rfl)
  have h2 := (quotientBundle_proj_lineSystem_values 0).2.2.1
  rw [zero_add] at h2
  exact h2 h1

/-- Two framed local systems give the same point of the moduli exactly when they are
isomorphic. -/
theorem moduli_mk_eq_iff {P : Subgroup G} {Y : Set X} (F F' : Flagged G P Y) :
    @Eq (Flagged.moduli G P Y) (Quot.mk _ F) (Quot.mk _ F') ↔ F.Iso F' :=
  ⟨fun h => ((MarkedDiscSanity.flaggedIso_equivalence P Y).eqvGen_iff).1
    (Quot.eqvGen_exact h), fun h => Quot.sound h⟩

/-- Every point of the moduli is the class of a framed local system. -/
theorem moduli_mk_surjective (P : Subgroup G) (Y : Set X) :
    @Function.Surjective (Flagged G P Y) (Flagged.moduli G P Y) (Quot.mk _) :=
  Quot.exists_rep

/-- The moduli of the trivial `ℤ`-local system on the line framed over the two points `0` and
`1`, with `P = 1`: framing the point `0` by `[0, 0]` and the point `1` by `[1, n]` gives, for
the integers `n`, pairwise different points of the moduli. An isomorphism is the multiplication
by one integer `c` over the connected line, and it takes the framing of `n` to that of `m` only
if `c = 0` and `c + n = m`. An isomorphism that need not commute with the action of `ℤ` could
permute each fibre, and would identify the framings of `1` and of `2`. -/
theorem moduli_twoPoints_injective :
    @Function.Injective ℤ (Flagged.moduli (Multiplicative ℤ) ⊥ ({0, 1} : Set ℝ)) fun n =>
      Quot.mk _ (framedTrivial ⊥ ({0, 1} : Set ℝ) fun y => Multiplicative.ofAdd (n * ⌊(y : ℝ)⌋)) := by
  intro n m h
  obtain ⟨f, hproj, hequiv, hflag⟩ := (moduli_mk_eq_iff _ _).1 h
  have hinj' : ∀ (L : GLocalSystem (Multiplicative ℤ) ℝ) (p q : L.E),
      (Quotient.mk _ p : L.quotientBundle ⊥) = Quotient.mk _ q → p = q := by
    intro L p q h
    obtain ⟨k, hk⟩ := Quotient.exact h
    have h1 : (k : (Multiplicative ℤ)ᵐᵒᵖ) = 1 :=
      MulOpposite.unop_injective
        (Subgroup.mem_bot.1 (k.2 : (k : (Multiplicative ℤ)ᵐᵒᵖ).unop ∈ (⊥ : Subgroup _)))
    rw [← hk, show k = 1 from Subtype.ext h1]
    exact one_smul _ q
  have hinj := hinj' (trivialBundle (Multiplicative ℤ) ℝ)
  have hsnd : Continuous fun p : TotalSpace (Multiplicative ℤ) (Trivial ℝ (Multiplicative ℤ)) =>
      (p.2 : Multiplicative ℤ) :=
    (continuous_snd.comp (Trivial.homeomorphProd ℝ (Multiplicative ℤ)).continuous).congr
      fun _ => rfl
  have hsec : Continuous fun x : ℝ =>
      (⟨x, 1⟩ : TotalSpace (Multiplicative ℤ) (Trivial ℝ (Multiplicative ℤ))) :=
    ((Trivial.homeomorphProd ℝ (Multiplicative ℤ)).symm.continuous.comp
      (continuous_id.prodMk continuous_const)).congr fun _ => rfl
  have hφ : Continuous fun x : ℝ => ((f ⟨x, 1⟩).2 : Multiplicative ℤ) :=
    hsnd.comp (f.continuous.comp hsec)
  have hc := PreconnectedSpace.constant inferInstance hφ (x := 0) (y := 1)
  -- the flag over `0`
  have h0 := hinj _ _ (hflag ⟨0, by simp⟩ ⟨0, 1⟩ (by
    change Quotient.mk _ _ = Quotient.mk _ _
    simp)).symm
  -- the flag over `1`
  have h1 := hinj _ _ (hflag ⟨1, by simp⟩ ⟨1, Multiplicative.ofAdd n⟩ (by
    change Quotient.mk _ _ = Quotient.mk _ _
    simp)).symm
  have h2 := hequiv (op (Multiplicative.ofAdd n)) ⟨1, 1⟩
  change f (⟨1, 1 * Multiplicative.ofAdd n⟩ :
      TotalSpace (Multiplicative ℤ) (Trivial ℝ (Multiplicative ℤ))) =
    (⟨(f ⟨1, 1⟩).1, (f ⟨1, 1⟩).2 * Multiplicative.ofAdd n⟩ :
      TotalSpace (Multiplicative ℤ) (Trivial ℝ (Multiplicative ℤ))) at h2
  rw [one_mul, h1] at h2
  have e0 : ((f ⟨0, 1⟩).2 : Multiplicative ℤ) = 1 := by
    rw [h0]; simp
  have e1 : Multiplicative.ofAdd m =
      ((f ⟨1, 1⟩).2 : Multiplicative ℤ) * Multiplicative.ofAdd n := by
    have := congrArg (fun p : TotalSpace (Multiplicative ℤ) (Trivial ℝ (Multiplicative ℤ)) =>
      (p.2 : Multiplicative ℤ)) h2
    simp only [Int.floor_one, mul_one] at this
    exact this
  rw [← hc, e0, one_mul] at e1
  exact (Multiplicative.ofAdd.injective e1).symm

end GLocalSystem.Sanity

namespace MarkedDiscSanity

open Set GLocalSystem GLocalSystem.Sanity FockGoncharovSurfaceSanity

/-- The bottom arc of `Σ₂`, between the marked points `(0, 0)` and `(1/2, 0)`, is an open
interval: it is homeomorphic to `(0, 1/2)` by the first coordinate. -/
def bottomArcHomeomorph : bottomArc ≃ₜ Ioo (0 : ℝ) (1 / 2) where
  toFun p := ⟨(p.1.1 : ℝ), p.2.1.1, p.2.1.2⟩
  invFun t := ⟨(⟨t.1, t.2.1.le, t.2.2.le.trans (by norm_num)⟩, ⊥), ⟨t.2.1, t.2.2⟩, rfl⟩
  left_inv := by
    rintro ⟨⟨a, b⟩, h, hb⟩
    have hb' : b = ⊥ := hb
    subst hb'
    rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

instance : SimplyConnectedSpace bottomArc :=
  haveI := (convex_Ioo (0 : ℝ) (1 / 2)).contractibleSpace ⟨1 / 4, by norm_num, by norm_num⟩
  haveI := bottomArcHomeomorph.contractibleSpace
  inferInstance

instance : LocallyPathConnectedSpace bottomArc :=
  haveI : LocallyPathConnectedSpace (Ioo (0 : ℝ) (1 / 2)) := isOpen_Ioo.locallyPathConnectedSpace
  bottomArcHomeomorph.isOpenEmbedding.locallyPathConnectedSpace

/-- Case (ii) on an arc of a marked surface: over the bottom arc of `Σ₂`, the arc of the
punctured boundary between the two marked points, every `ℤ`-local system on the square, trivial
or not, has exactly two flat sections of `L/2ℤ`, one for each of the two flags over a point of
the arc; neither flag is excluded by a monodromy. -/
theorem card_flatSection_bottomArc (L : GLocalSystem (Multiplicative ℤ) Sq) :
    Nat.card (L.FlatSection (Subgroup.zpowers (Multiplicative.ofAdd (2 : ℤ))) bottomArc) = 2 := by
  have hq : ((⟨1 / 4, by norm_num, by norm_num⟩, ⊥) : Sq) ∈ bottomArc :=
    ⟨⟨bot_lt_iff_ne_bot.2 fun h => by
      have := congrArg Subtype.val h; norm_num at this,
      show (1 / 4 : ℝ) < 1 / 2 by norm_num⟩, rfl⟩
  rw [card_flatSection_of_simplyConnected L _ bottomArc ⟨_, hq⟩, Subgroup.index_eq_card,
    card_quotient_zpowers_two]

end MarkedDiscSanity

section BorelReduction

open MulOpposite

namespace GLocalSystem.Sanity

variable {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] {X : Type}
  [TopologicalSpace X]

/-- Agreement (FG p. 43, item 1, `P = B`, `Y` the punctured boundary): `β : Y → L_B` is the
framing of a framed local system `(L, β)` (`GLocalSystem.Flagged`) iff it is a continuous (flat)
choice, at every point `y` of `Y`, of a reduction of the fibre `L_y` to `B`: the points `q` with
`[q] = β y` form exactly one `B`-orbit `p · B` of a point `p` over `y` (a principal `B`-subspace of
the fibre). -/
theorem flagged_borelReduction_agreement (L : GLocalSystem G X) (B : Subgroup G) (Y : Set X)
    (β : Y → L.quotientBundle B) :
    (∃ β' : L.FlatSection B Y, (⟨L, β'⟩ : GLocalSystem.Flagged G B Y).flag.1 = β) ↔
      Continuous β ∧ ∀ y : Y, ∃ p : L.E, L.proj p = y ∧
        {q : L.E | (Quotient.mk _ q : L.quotientBundle B) = β y} =
          Set.range fun b : B => op (b : G) • p := by
  constructor
  · rintro ⟨β', rfl⟩
    refine ⟨β'.2.1, fun y => ?_⟩
    obtain ⟨p, hp⟩ := Quotient.exists_rep (β'.1 y)
    refine ⟨p, ?_, ?_⟩
    · have h := β'.2.2 y
      rw [← hp] at h
      exact h
    · ext q
      simp only [Set.mem_ofPred_eq, Set.mem_range]
      change Quotient.mk _ q = β'.1 y ↔ _
      rw [← hp]
      constructor
      · intro h
        obtain ⟨⟨k, hk⟩, hkq⟩ := Quotient.exact h
        exact ⟨⟨k.unop, Subgroup.mem_op.1 hk⟩, hkq⟩
      · rintro ⟨b, rfl⟩
        exact Quotient.sound ⟨⟨op (b : G), Subgroup.mem_op.2 b.2⟩, rfl⟩
  · rintro ⟨hc, h⟩
    refine ⟨⟨β, hc, fun y => ?_⟩, rfl⟩
    obtain ⟨p, hp, hq⟩ := h y
    have hm : p ∈ {q : L.E | (Quotient.mk _ q : L.quotientBundle B) = β y} := by
      rw [hq]; exact ⟨1, by simp⟩
    have hm' : (Quotient.mk _ p : L.quotientBundle B) = β y := hm
    rw [← hm']
    exact hp

end GLocalSystem.Sanity

end BorelReduction
