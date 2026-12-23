/-
Lifts to hyperbolic space of the tetrahedra of an ideal triangulation.
-/
import Canon.Hyperbolic.BlochInvariant.Proofs.Cusps
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.CuspBalls
import Canon.Lemmas.Hyperbolic.IdealMoebius
import Canon.Lemmas.Hyperbolic.IdealVertex
import Canon.Lemmas.Hyperbolic.SiteCells.ParabolicCentres
import Canon.Lemmas.SpineCalculus.EpsteinPenner.CuspSiteCells
import Canon.ThreeDIndex.Invariance.Proofs.Development
import Canon.ThreeDIndex.Invariance.Proofs.Efficient.Lift
import Canon.ThreeDIndex.Subordinate

/-!
# Lifts of the tetrahedra

The deck transformations of an oriented hyperbolic structure act on the lifts of the tetrahedra,
simply transitively on those of one tetrahedron, and compatibly with gluing and with ideal
vertices.  A choice of one lift of each tetrahedron therefore gives a development on the parabolic
fixed points.

## Main definitions

* `SpineCalculus.Lift.smul`: the translates of a lift.
* `SpineCalculus.Lift.cuspDevelopment`: the development of the chosen lifts.

## Main results

* `SpineCalculus.Lift.existsUnique_smul`, `SpineCalculus.Lift.vertex_smul`
* `SpineCalculus.eq_one_of_smul_cusp_eq`: two fixed cusps make an element the identity.
-/

noncomputable section

open scoped Manifold Topology MatrixGroups OnePoint
open Set Filter Equiv TuraevViro TuraevViro.GluedTetrahedra Hyperbolic Hyperbolic.CompleteStructure
  Hyperbolic.SiteCells

namespace SpineCalculus

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  {T : GluedTetrahedra M} {S : CompleteStructure ↥((𝓡∂ 3).interior M)}

/-! ### The action at infinity -/

/-- The matrix of an element of an oriented structure. -/
abbrev deckMatrix (hS : S.IsOriented) (γ : S.Γ) : SL(2, ℂ) := (lift hS).toFun γ

/-- The matrix gives the isometry. -/
theorem moebius_deckMatrix (hS : S.IsOriented) (γ : S.Γ) : moebius (deckMatrix hS γ) = γ.1 :=
  moebius_lift hS γ

/-- An element fixing two different parabolic fixed points is the identity. -/
theorem eq_one_of_smul_cusp_eq {X : Type*} [TopologicalSpace X] {R : CompleteStructure X}
    (hR : R.IsOriented) {k : ℕ} {m l : Fin k → R.Γ} {g : Fin k → SL(2, ℂ)} {a b : Fin k → ℂ}
    (h : R.IsCuspCoordinates m l g a b) (hk : 0 < k) {γ : R.Γ} {p q : R.Cusp} (hpq : p ≠ q)
    (hp : letI := cuspAction hR; γ • p = p) (hq : letI := cuspAction hR; γ • q = q) : γ = 1 := by
  classical
  obtain ⟨v, hv⟩ := exists_cuspPoint_eq (hΓ := hR) h p.2
  obtain ⟨w, hw⟩ := exists_cuspPoint_eq (hΓ := hR) h q.2
  have hfix : ∀ (r : R.Cusp) (u : CuspSite hR g), cuspPoint hR g u = r.1 →
      (letI := cuspAction hR; γ • r = r) → γ • u = u := fun r u hu hr =>
    EpsteinPenner.cuspPoint_injective h ((EpsteinPenner.cuspPoint_smul (moebius_lift hR γ) u).trans
      ((congrArg (moebiusAtInfinity _) hu).trans ((congrArg Subtype.val hr).trans hu.symm)))
  refine (cuspSiteAction hk h).eq_one_of_smul_eq (A := {v, w}) ?_ ?_
  · rw [Finset.card_pair fun e => hpq (Subtype.ext (by rw [← hv, ← hw, e]))]
    exact one_lt_two
  · rw [Finset.smul_finset_insert, Finset.smul_finset_singleton, hfix p v hv hp, hfix q w hw hq]

/-! ### Lifts -/

namespace Lift

/-- The translate of a lift by a deck transformation. -/
def smul (γ : S.Γ) (L : T.Lift S) : T.Lift S where
  tet := L.tet
  map := ⟨fun x => γ.1 (L.map x), γ.1.continuous.comp L.map.continuous⟩
  proj_map x := by
    rw [← L.proj_map x]
    refine congrArg Subtype.val ?_
    show S.proj (γ.1 (L.map x)) = S.proj (L.map x)
    exact congrArg S.homeomorph.symm (Quotient.sound (MulAction.orbitRel_apply.2 ⟨γ, rfl⟩))

/-- The map of a translated lift. -/
theorem smul_map (γ : S.Γ) (L : T.Lift S) (x : puncturedTetrahedron) :
    (smul γ L).map x = γ.1 (L.map x) := rfl

/-- A deck transformation with a fixed point is the identity. -/
theorem eq_of_apply_eq {γ δ : S.Γ} {p : UpperHalfSpace} (h : γ.1 p = δ.1 p) : γ = δ := by
  refine (inv_mul_eq_one.1 (Subtype.ext (S.free _ (δ⁻¹ * γ).2 p ?_))).symm
  show δ.1.symm (γ.1 p) = p
  rw [h]
  exact δ.1.symm_apply_apply p

/-- Two lifts of one tetrahedron differ by exactly one deck transformation. -/
theorem existsUnique_smul {L L' : T.Lift S} (ht : L.tet = L'.tet) :
    ∃! γ : S.Γ, smul γ L = L' := by
  obtain ⟨γ, hγ, hmap⟩ := SpineCalculus.exists_deck ht
  refine ⟨⟨γ, hγ⟩, lift_ext ht centre (hmap centre).symm, fun δ hδ =>
    eq_of_apply_eq (p := L.map centre) ?_⟩
  rw [← hmap centre, ← hδ]
  rfl

/-- The identity keeps a lift. -/
theorem one_smul (L : T.Lift S) : smul 1 L = L :=
  lift_ext rfl centre rfl

/-- Translations of lifts compose. -/
theorem mul_smul (γ δ : S.Γ) (L : T.Lift S) : smul (γ * δ) L = smul γ (smul δ L) :=
  lift_ext rfl centre rfl

/-- Gluing commutes with the deck transformations. -/
theorem isGlued_smul {L L' : T.Lift S} {b : Fin 4} (h : L.IsGlued b L') (γ : S.Γ) :
    (smul γ L).IsGlued b (smul γ L') :=
  ⟨h.1, fun x y hx hy => congrArg γ.1 (h.2 x y hx hy)⟩

/-- The translate of a lift has the translated ideal vertices. -/
theorem hasIdealVertices_smul (hS : S.IsOriented) {L : T.Lift S} {v : Fin 4 → OnePoint ℂ}
    (hv : L.HasIdealVertices v) (γ : S.Γ) :
    (smul γ L).HasIdealVertices fun a => moebiusAtInfinity ((lift hS).toFun γ) (v a) := by
  intro a y hy hya
  refine ((tendsto_smul_idealNhds ((lift hS).toFun γ) (v a)).comp (hv a y hy hya)).congr
    fun x => ?_
  exact moebius_lift_apply hS γ (L.map x)

/-- The vertices of a translate. -/
theorem vertex_smul [T2Space M] [CompactSpace M] (hS : S.IsOriented)
    {v : T.Lift S → Fin 4 → OnePoint ℂ}
    (hv : ∀ L : T.Lift S, L.HasIdealVertices (v L)) (γ : S.Γ) (L : T.Lift S) :
    v (smul γ L) = fun a => moebiusAtInfinity ((lift hS).toFun γ) (v L a) :=
  funext fun a => vert_unique (hv _) (hasIdealVertices_smul hS (hv L) γ a)

/-! ### The development -/

variable [T2Space M] [CompactSpace M]

/-- A chosen lift of each tetrahedron. -/
def base (t : T.Tet) : T.Lift S :=
  (SpineCalculus.exists_lift (S := S) t).choose

/-- The chosen lift of a tetrahedron lies over it. -/
theorem base_tet (t : T.Tet) : (base (S := S) t).tet = t :=
  (SpineCalculus.exists_lift (S := S) t).choose_spec

/-- Gluing is symmetric. -/
theorem isGlued_symm {L L' : T.Lift S} {b : Fin 4} (h : L.IsGlued b L') :
    L'.IsGlued (T.neighbourSide L.tet b).2 L := by
  rw [eq_neighbourLift h]
  have := isGlued_neighbourLift (neighbourLift L b) (T.neighbourSide L.tet b).2
  rwa [neighbourLift_neighbourLift] at this

/-- The element that moves the chosen lift of the neighbour next to that of the tetrahedron. -/
theorem exists_deck (t : T.Tet) (b : Fin 4) :
    ∃ γ : S.Γ, (base (S := S) t).IsGlued b (smul γ (base (T.neighbourSide t b).1)) := by
  obtain ⟨L', hL', -⟩ := existsUnique_isGlued (base (S := S) t) b
  obtain ⟨γ, hγ, -⟩ := existsUnique_smul (L := base (S := S) (T.neighbourSide t b).1) (L' := L')
    (by rw [base_tet, hL'.1, base_tet])
  exact ⟨γ, hγ ▸ hL'⟩

/-- The element of `exists_deck` is unique. -/
theorem deck_eq_of_isGlued {L : T.Lift S} {b : Fin 4} {γ δ : S.Γ}
    {u : T.Tet} (hγ : L.IsGlued b (smul γ (base u))) (hδ : L.IsGlued b (smul δ (base u))) :
    γ = δ := by
  obtain ⟨L', -, hu⟩ := existsUnique_isGlued L b
  obtain ⟨ε, -, hε⟩ := existsUnique_smul (L := base (S := S) u) (L' := smul γ (base u)) rfl
  exact (hε _ rfl).trans (hε _ ((hu _ hδ).trans (hu _ hγ).symm)).symm

/-- The development of the chosen lifts on the parabolic fixed points. -/
def cuspDevelopment (hS : S.IsOriented) (v : T.Lift S → Fin 4 → OnePoint ℂ)
    (hv : ∀ L : T.Lift S, L.HasIdealVertices (v L))
    (hp : ∀ L a, IsParabolicFixedPoint S.Γ (v L a)) :
    letI := cuspAction hS
    Development T S.Γ S.Cusp :=
  letI := cuspAction hS
  { vertex := fun t a => ⟨v (base t) a, hp _ a⟩
    deck := fun t b => (exists_deck t b).choose
    deck_neighbour := fun t b => by
      refine deck_eq_of_isGlued
        (exists_deck (S := S) (T.neighbourSide t b).1 (T.neighbourSide t b).2).choose_spec ?_
      have h3 := isGlued_smul (isGlued_symm (exists_deck (S := S) t b).choose_spec)
        (exists_deck (S := S) t b).choose⁻¹
      rw [← mul_smul, inv_mul_cancel, one_smul, base_tet] at h3
      simpa only [T.neighbourSide_neighbourSide] using h3
    vertex_neighbour := fun t b a ha => by
      have h := (exists_deck (S := S) t b).choose_spec
      have e := vert_eq_of_isGlued hv h ha
      rw [vertex_smul hS hv, base_tet] at e
      exact Subtype.ext e }

/-- The vertices of the lifts are the translates of the vertices of the development. -/
theorem exists_eq_smul_base (L : T.Lift S) :
    ∃! γ : S.Γ, smul γ (base L.tet) = L :=
  existsUnique_smul (base_tet L.tet)

end Lift

end SpineCalculus

end
