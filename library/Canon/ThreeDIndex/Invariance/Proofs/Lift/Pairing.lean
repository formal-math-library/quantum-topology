/-
The pairing of the sides of the lifted tetrahedra of a development.
-/
import Canon.Lemmas.SpineCalculus.PolygonFlips.Filled
import Canon.ThreeDIndex.Invariance.Proofs.Lift.Basic
import Canon.ThreeDIndex.Invariance.Proofs.MoveCriteria
import Canon.ThreeDIndex.Invariance.Proofs.MoveTransport.Linked

/-!
# The pairing of a development

The lifted tetrahedra of a development are the pairs of a group element and a tetrahedron, glued
across their sides by the deck transformations.  An equivariant bijection of the lifted tetrahedra
of two developments that keeps the vertices and the neighbours and is even is a renumbering across
which the developments agree; so it links them.  In a filled complex equivariance and evenness
need only be checked at the solid tetrahedra.

## Main definitions

* `SpineCalculus.Development.liftVert`, `SpineCalculus.Development.liftNb`
* `SpineCalculus.Development.IsLiftIso`: a bijection keeps vertices and neighbours.
* `SpineCalculus.Lift.pairEquiv`: the lifted tetrahedra of `cuspDevelopment` are the lifts.

## Main results

* `SpineCalculus.Development.isPairing_lift`
* `SpineCalculus.Development.IsLiftIso.exists_renumbering`
* `SpineCalculus.isIndexLinked_of_equiv`
-/

noncomputable section

open Finset Function Equiv TuraevViro TuraevViro.GluedTetrahedra
open Hyperbolic Hyperbolic.CompleteStructure Hyperbolic.SiteCells
open SpineCalculus.PolygonFlips SpineCalculus.MoveTransport
open scoped Manifold

namespace SpineCalculus

/-- A property that passes to neighbours passes from the exposed sides to the laid tetrahedra. -/
theorem PolygonFlips.IsLaid.forall_of_nb {Λ ι : Type*} [DecidableEq ι] {vert : Λ → Fin 4 → ι}
    {nb : Λ × Fin 4 → Λ × Fin 4} {F : Finset ι} {X Y : Set (Λ × Fin 4)} {l : List Λ}
    {Q : Λ → Prop} (hl : IsLaid vert nb F X l Y) (hnn : ∀ s, nb (nb s) = s)
    (hQ : ∀ s, Q s.1 → Q (nb s).1) (hX : ∀ s ∈ X, Q s.1) : ∀ L ∈ l, Q L := by
  induction hl with
  | nil => simp
  | @cons X Y L l a a' ha _ _ _ _ ih =>
    have hL : Q L := by simpa only [hnn] using hQ _ (hX _ ha)
    refine List.forall_mem_cons.2 ⟨hL, ih fun s hs => ?_⟩
    obtain hs | hs := hs
    exacts [hX s hs.1, hs.1.symm ▸ hL]

/-- A property that passes to neighbours holds in a filled complex as soon as it does at the solid
tetrahedra. -/
theorem PolygonFlips.IsFilledBy.forall_of_nb {Λ ι κ : Type*} [DecidableEq ι] {K : CellShape ι κ}
    {vert : Λ → Fin 4 → ι} {nb : Λ × Fin 4 → Λ × Fin 4} {solid : Finset ι → Set Λ}
    {list : κ → List Λ} {Q : Λ → Prop} (h : IsFilledBy K vert nb solid list)
    (hQ : ∀ s, Q s.1 → Q (nb s).1) (hsolid : ∀ P, ∀ L ∈ solid P, Q L) (L : Λ) : Q L := by
  obtain ⟨P, hP⟩ | ⟨i, hi⟩ := h.cover L
  · exact hsolid P L hP
  · obtain ⟨Y, hl, -⟩ := h.laid i
    exact hl.forall_of_nb h.pairing.nb_nb hQ (fun s hs => hsolid _ _ hs.1) L hi

namespace Development

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M'] {T : GluedTetrahedra M}
  {T' : GluedTetrahedra M'} {G P : Type*} [Group G] [MulAction G P] (D : Development T G P)

/-- The vertices of a lifted tetrahedron. -/
def liftVert (L : G × T.Tet) (a : Fin 4) : P :=
  L.1 • D.vertex L.2 a

/-- The lifted side glued to a lifted side. -/
def liftNb (s : (G × T.Tet) × Fin 4) : (G × T.Tet) × Fin 4 :=
  ((s.1.1 * D.deck s.1.2 s.2, (T.neighbourSide s.1.2 s.2).1), (T.neighbourSide s.1.2 s.2).2)

/-- The vertices of a translate. -/
theorem liftVert_mul (γ : G) (L : G × T.Tet) (a : Fin 4) :
    D.liftVert (γ * L.1, L.2) a = γ • D.liftVert L a :=
  mul_smul γ L.1 _

/-- The neighbours of a translate. -/
theorem liftNb_mul (γ : G) (L : G × T.Tet) (b : Fin 4) :
    (D.liftNb ((γ * L.1, L.2), b)).1 =
      (γ * (D.liftNb (L, b)).1.1, (D.liftNb (L, b)).1.2) :=
  Prod.ext (mul_assoc γ L.1 _) rfl

/-- Across a side the gluing permutation keeps the lifted vertices. -/
theorem liftVert_liftNb (L : G × T.Tet) {a b : Fin 4} (h : a ≠ b) :
    D.liftVert (D.liftNb (L, b)).1 (T.gluingPerm L.2 b a) = D.liftVert L a := by
  simp only [liftVert, liftNb, mul_smul, D.vertex_neighbour L.2 b a h]

variable [DecidableEq P] (hinj : ∀ t, Injective (D.vertex t))
include hinj

omit [DecidableEq P] in
/-- The vertices of every lifted tetrahedron are different. -/
theorem injective_liftVert (L : G × T.Tet) : Injective (D.liftVert L) :=
  fun _ _ h => hinj L.2 (smul_left_cancel _ h)

/-- **The lifted tetrahedra are glued in pairs along equal triangles.** -/
theorem isPairing_lift : IsPairing D.liftVert D.liftNb where
  injective := D.injective_liftVert hinj
  nb_nb := by
    rintro ⟨⟨c, t⟩, b⟩
    simp only [liftNb, D.deck_neighbour, mul_inv_cancel_right, T.neighbourSide_neighbourSide]
  nb_ne := by
    rintro ⟨⟨c, t⟩, b⟩ h
    exact T.neighbourSide_ne t b (Prod.ext
      (congrArg (fun s : (G × T.Tet) × Fin 4 => s.1.2) h :)
      (congrArg (fun s : (G × T.Tet) × Fin 4 => s.2) h :))
  verts_nb := by
    rintro ⟨⟨c, t⟩, b⟩
    ext x
    simp only [sideVerts, mem_image, mem_erase, mem_univ, and_true]
    constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨a, rfl⟩ := (T.gluingPerm t b).surjective a
      have hab : a ≠ b := fun e => ha (e ▸ T.gluingPerm_apply_self t b)
      exact ⟨a, hab, (D.liftVert_liftNb (c, t) hab).symm⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨T.gluingPerm t b a, gluingPerm_apply_ne ha, D.liftVert_liftNb (c, t) ha⟩

omit hinj

variable (D' : Development T' G P)

/-- A bijection of lifted tetrahedra keeps the sets of vertices and the neighbours. -/
structure IsLiftIso (Φ : G × T.Tet ≃ G × T'.Tet) : Prop where
  injective : ∀ t, Injective (D.vertex t)
  injective' : ∀ t, Injective (D'.vertex t)
  tetVerts_eq : ∀ L, tetVerts D'.liftVert (Φ L) = tetVerts D.liftVert L
  nb_eq : ∀ s s', Φ s.1 = s'.1 → sideVerts D.liftVert s = sideVerts D'.liftVert s' →
    Φ (D.liftNb s).1 = (D'.liftNb s').1

variable {D D'} {Φ : G × T.Tet ≃ G × T'.Tet}

/-- The renumbering of the vertices of a lifted tetrahedron. -/
theorem IsLiftIso.exists_perm (h : IsLiftIso D D' Φ) (L : G × T.Tet) :
    ∃ σ : Perm (Fin 4), ∀ a, D'.liftVert (Φ L) (σ a) = D.liftVert L a := by
  have hmem : ∀ a, ∃ c, D'.liftVert (Φ L) c = D.liftVert L a := fun a => by
    have hm : D.liftVert L a ∈ tetVerts D'.liftVert (Φ L) := by
      rw [h.tetVerts_eq L]
      exact mem_image_of_mem _ (mem_univ a)
    obtain ⟨c, -, hc⟩ := mem_image.1 hm
    exact ⟨c, hc⟩
  choose σ hσ using hmem
  exact ⟨Equiv.ofBijective σ (Finite.injective_iff_bijective.1 fun a b e =>
    D.injective_liftVert h.injective L (by rw [← hσ, e, hσ])), hσ⟩

/-- The renumbering of the sides. -/
theorem IsLiftIso.sideVerts_eq {L : G × T.Tet} {σ : Perm (Fin 4)}
    (hσ : ∀ a, D'.liftVert (Φ L) (σ a) = D.liftVert L a) (b : Fin 4) :
    sideVerts D.liftVert (L, b) = sideVerts D'.liftVert (Φ L, σ b) := by
  simp only [sideVerts]
  conv_rhs => rw [← image_univ_equiv σ, ← image_erase σ.injective, image_image]
  exact image_congr fun a _ => (hσ a).symm

/-- The bijection takes neighbours to neighbours. -/
theorem IsLiftIso.map_nb (h : IsLiftIso D D' Φ) {L : G × T.Tet} {σ : Perm (Fin 4)}
    (hσ : ∀ a, D'.liftVert (Φ L) (σ a) = D.liftVert L a) (b : Fin 4) :
    Φ (D.liftNb (L, b)).1 = (D'.liftNb (Φ L, σ b)).1 :=
  h.nb_eq (L, b) (Φ L, σ b) rfl (IsLiftIso.sideVerts_eq hσ b)

/-- The renumberings of two neighbours differ by the gluings. -/
theorem IsLiftIso.perm_nb (h : IsLiftIso D D' Φ) {L : G × T.Tet} {σ τ : Perm (Fin 4)} {b : Fin 4}
    (hσ : ∀ a, D'.liftVert (Φ L) (σ a) = D.liftVert L a)
    (hτ : ∀ a, D'.liftVert (Φ (D.liftNb (L, b)).1) (τ a) = D.liftVert (D.liftNb (L, b)).1 a) :
    τ * T.gluingPerm L.2 b = T'.gluingPerm (Φ L).2 (σ b) * σ := by
  have hoff : ∀ a, a ≠ b →
      (τ * T.gluingPerm L.2 b) a = (T'.gluingPerm (Φ L).2 (σ b) * σ) a := fun a ha => by
    refine D'.injective_liftVert h.injective' (D'.liftNb (Φ L, σ b)).1 ?_
    simp only [Perm.mul_apply]
    rw [D'.liftVert_liftNb (Φ L) (σ.injective.ne ha), hσ, ← h.map_nb hσ b, hτ,
      D.liftVert_liftNb L ha]
  refine Equiv.ext fun a => ?_
  by_cases ha : a = b
  · subst ha
    obtain ⟨x, hx⟩ := (T'.gluingPerm (Φ L).2 (σ a) * σ).surjective ((τ * T.gluingPerm L.2 a) a)
    by_cases hxa : x = a
    · exact hx.symm.trans (congrArg _ hxa)
    · exact absurd ((τ * T.gluingPerm L.2 a).injective ((hoff x hxa).trans hx)) hxa
  · exact hoff a ha

/-- Evenness of the renumbering at a lifted tetrahedron. -/
def IsEvenAt (D : Development T G P) (D' : Development T' G P) (Φ : G × T.Tet ≃ G × T'.Tet)
    (L : G × T.Tet) : Prop :=
  ∀ σ : Perm (Fin 4), (∀ a, D'.liftVert (Φ L) (σ a) = D.liftVert L a) → Perm.sign σ = 1

/-- Evenness passes to neighbours across odd gluings. -/
theorem IsLiftIso.isEvenAt_nb (h : IsLiftIso D D' Φ) (hT : T.IsOrientedIdeal)
    (hT' : T'.IsOrientedIdeal) (s : (G × T.Tet) × Fin 4) (he : IsEvenAt D D' Φ s.1) :
    IsEvenAt D D' Φ (D.liftNb s).1 := by
  intro τ hτ
  obtain ⟨σ, hσ⟩ := h.exists_perm s.1
  have e := congrArg Perm.sign (h.perm_nb (b := s.2) hσ hτ)
  simpa [hT.sign_gluingPerm, hT'.sign_gluingPerm, he σ hσ] using e

/-- Equivariance passes to neighbours. -/
theorem IsLiftIso.map_mul_nb (h : IsLiftIso D D' Φ) (γ : G) (s : (G × T.Tet) × Fin 4)
    (he : Φ (γ * s.1.1, s.1.2) = (γ * (Φ s.1).1, (Φ s.1).2)) :
    Φ (γ * (D.liftNb s).1.1, (D.liftNb s).1.2) =
      (γ * (Φ (D.liftNb s).1).1, (Φ (D.liftNb s).1).2) := by
  obtain ⟨σ, hσ⟩ := h.exists_perm s.1
  have hσ' : ∀ a, D'.liftVert (Φ (γ * s.1.1, s.1.2)) (σ a) = D.liftVert (γ * s.1.1, s.1.2) a :=
    fun a => by rw [he, D'.liftVert_mul, hσ, D.liftVert_mul]
  rw [← D.liftNb_mul γ s.1 s.2, h.map_nb hσ' s.2, he, D'.liftNb_mul, h.map_nb hσ s.2]

/-- **An equivariant even bijection is a renumbering, and the developments agree across it.** -/
theorem IsLiftIso.exists_renumbering (h : IsLiftIso D D' Φ)
    (hequiv : ∀ (γ : G) L, Φ (γ * L.1, L.2) = (γ * (Φ L).1, (Φ L).2))
    (heven : ∀ L, IsEvenAt D D' Φ L) :
    ∃ (R : Renumbering T T') (k : T.Tet → G), AgreesRenumbering R D D' k := by
  choose σ hσ using h.exists_perm
  set e : T.Tet → T'.Tet := fun t => (Φ (1, t)).2 with he
  set k : T.Tet → G := fun t => (Φ (1, t)).1 with hk
  have hΦ : ∀ c t, Φ (c, t) = (c * k t, e t) := fun c t => by
    simpa [he, hk] using hequiv c (1, t)
  have hbij : Bijective e := by
    refine ⟨fun t u htu => ?_, fun t' => ⟨(Φ.symm (1, t')).2, ?_⟩⟩
    · have := Φ.injective (a₁ := (1, t)) (a₂ := (k t * (k u)⁻¹, u)) (by
        rw [hΦ, hΦ, inv_mul_cancel_right, one_mul, htu])
      exact congrArg Prod.snd this
    · exact (congrArg Prod.snd (hΦ (Φ.symm (1, t')).1 (Φ.symm (1, t')).2)).symm.trans
        (congrArg Prod.snd (Φ.apply_symm_apply _))
  have hnb : ∀ t b, (T'.neighbourSide (e t) (σ (1, t) b)).1 = e (T.neighbourSide t b).1 ∧
      D'.deck (e t) (σ (1, t) b) = (k t)⁻¹ * D.deck t b * k (T.neighbourSide t b).1 := by
    intro t b
    have := h.map_nb (hσ (1, t)) b
    simp only [liftNb, hΦ, one_mul] at this
    simp only [Prod.mk.injEq] at this
    exact ⟨this.2.symm, by rw [mul_assoc, this.1, inv_mul_cancel_left]⟩
  have hv : ∀ c t a, D'.liftVert (Φ (c, t)) (σ (1, t) a) = D.liftVert (c, t) a := fun c t a => by
    have := congrArg (c • ·) (hσ (1, t) a)
    simp only [liftVert, hΦ, smul_smul, mul_one, one_mul] at this ⊢
    exact this
  have hgl : ∀ t b, T'.gluingPerm (e t) (σ (1, t) b) =
      σ (1, (T.neighbourSide t b).1) * T.gluingPerm t b * (σ (1, t))⁻¹ := by
    intro t b
    have := h.perm_nb (L := (1, t)) (b := b) (hσ _) (hv _ (T.neighbourSide t b).1)
    rw [this, mul_inv_cancel_right]
  refine ⟨{ tet := Equiv.ofBijective e hbij
            num := fun t => σ (1, t)
            sign := fun t => heven (1, t) _ (hσ _)
            neighbour := fun t b => Prod.ext (hnb t b).1 ?_
            gluing := hgl }, fun t => (k t)⁻¹, fun t a => ?_, fun t b => ?_⟩
  · show (T'.neighbourSide (e t) (σ (1, t) b)).2 = σ (1, (T.neighbourSide t b).1) _
    rw [← T'.gluingPerm_apply_self, hgl]
    simp [T.gluingPerm_apply_self]
  · have := hσ (1, t) a
    simp only [liftVert, hΦ, one_mul, one_smul] at this
    exact eq_inv_smul_iff.2 this
  · rw [inv_inv]
    exact (hnb t b).2

end Development

/-- **An isomorphism of lifted tetrahedra links.** -/
theorem isIndexLinked_of_equiv {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] {r : ℕ} {G P A : Type*} [Group G] [MulAction G P]
    [DecidableEq P] [AddCommGroup A] [IsAddTorsionFree A] {T T' : GluedTetrahedra M}
    {D : Development T G P} {D' : Development T' G P} {ξ : Shift G P A}
    (hM : Nonempty (Manifold3.BoundaryTori M r))
    (hfree : ∀ (g : G) (p q : P), p ≠ q → g • p = p → g • q = q → g = 1)
    (hT : T.IsTorusCusped) (hT' : T'.IsTorusCusped) (hE : T.IsOneEfficient)
    (hE' : T'.IsOneEfficient) (hD : D.IsFaithful ξ) {Φ : G × T.Tet ≃ G × T'.Tet}
    (h : Development.IsLiftIso D D' Φ)
    (hequiv : ∀ (γ : G) L, Φ (γ * L.1, L.2) = (γ * (Φ L).1, (Φ L).2))
    (heven : ∀ L, Development.IsEvenAt D D' Φ L) : IsIndexLinked ξ D D' :=
  let ⟨_, _, hagree⟩ := h.exists_renumbering hequiv heven
  isIndexLinked_relabelling hM hfree hT hT' hE hE' h.injective' hagree hD

namespace Lift

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [T2Space M]
  [CompactSpace M] {T : GluedTetrahedra M} {S : CompleteStructure ↥((𝓡∂ 3).interior M)}

/-- The lifted tetrahedra of the development of the chosen lifts are the lifts. -/
def pairEquiv : S.Γ × T.Tet ≃ T.Lift S where
  toFun p := smul p.1 (base p.2)
  invFun L := ((exists_eq_smul_base L).choose, L.tet)
  left_inv p := by
    have e : (smul p.1 (base (S := S) p.2)).tet = p.2 := base_tet p.2
    refine Prod.ext ?_ e
    refine (exists_eq_smul_base (smul p.1 (base p.2))).unique
      (exists_eq_smul_base (smul p.1 (base p.2))).choose_spec.1 ?_
    rw [e]
  right_inv L := (exists_eq_smul_base L).choose_spec.1

/-- The tetrahedron of a lifted tetrahedron. -/
theorem pairEquiv_tet (p : S.Γ × T.Tet) : (pairEquiv p).tet = p.2 :=
  base_tet p.2

/-- Translates correspond. -/
theorem pairEquiv_mul (γ : S.Γ) (p : S.Γ × T.Tet) :
    pairEquiv (γ * p.1, p.2) = smul γ (pairEquiv p) :=
  mul_smul γ p.1 _

variable (hS : S.IsOriented) (v : T.Lift S → Fin 4 → OnePoint ℂ)
  (hv : ∀ L : T.Lift S, L.HasIdealVertices (v L))
  (hp : ∀ L a, IsParabolicFixedPoint S.Γ (v L a))

/-- The vertices correspond. -/
theorem liftVert_cuspDevelopment (p : S.Γ × T.Tet) (a : Fin 4) :
    letI := cuspAction hS
    ((cuspDevelopment hS v hv hp).liftVert p a).1 = v (pairEquiv p) a :=
  (congrFun (vertex_smul hS hv p.1 (base p.2)) a).symm

/-- Glued lifts correspond to neighbours. -/
theorem isGlued_pairEquiv (p : S.Γ × T.Tet) (b : Fin 4) :
    letI := cuspAction hS
    (pairEquiv p).IsGlued b (pairEquiv ((cuspDevelopment hS v hv hp).liftNb (p, b)).1) := by
  have h := isGlued_smul (exists_deck (S := S) p.2 b).choose_spec p.1
  rw [← mul_smul] at h
  exact h

/-- The neighbour in the pairing is the glued lift. -/
theorem pairEquiv_liftNb_eq {p : S.Γ × T.Tet} {b : Fin 4} {L' : T.Lift S}
    (h : (pairEquiv p).IsGlued b L') :
    letI := cuspAction hS
    pairEquiv ((cuspDevelopment hS v hv hp).liftNb (p, b)).1 = L' :=
  ((existsUnique_isGlued (pairEquiv p) b).unique (isGlued_pairEquiv hS v hv hp p b) h)

end Lift

end SpineCalculus

end
