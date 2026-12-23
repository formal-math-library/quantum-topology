import Canon.Other.Proofs.Lemmas.Manifold.Relative.PathValue
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Composite.InSpace
import Canon.Other.Proofs.TQFT.NonSemisimple.Pants
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# A union of planar cobordisms is planar

Two decorated cobordisms lie planar in two regions of space and are glued along their collars, so
that the composite lies in space as the union. Its graph is in the upper half of the plane and
framed parallel to it as those of the halves are. When the lower half of the union is simply
connected, every base point there is joined below in its half to a base point of the common
surface, and any two of these are joined below in one of the halves, the class vanishes on paths
in the lower half. So the composite is planar in the union.

## Main results

* `Canon.DecoratedCobordism.IsCollarGluing.isPlanarIn_union`;
* `Canon.DecoratedCobordism.IsCollarGluing.exists_isPlanarIn_union`.
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.DecoratedCobordism

open Canon.Manifold

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {r : ℕ} [r.AtLeastTwo]

/-- The closed lower half of space. -/
private abbrev lowHalf : Set E3 := {v | v 2 ≤ 0}

/-- The framing of the plane is linear. -/
private lemma planeFraming_smul (a : ℝ) (v : E3) :
    planeFraming (a • v) = a • planeFraming v := by
  ext i; fin_cases i <;> simp [planeFraming]

/-- Homotopic paths have the same value. -/
private lemma pathValue_eq_of_homotopic {X : Type} [TopologicalSpace X] {A : Type}
    [AddCommGroup A] {s : Set X} {p q : X} {γ δ : Path p q} (h : γ.Homotopic δ) (hp : p ∈ s)
    (hq : q ∈ s) (c : RelativeCohomologyOne X A s) :
    RelativeCohomologyOne.pathValue γ hp hq c = RelativeCohomologyOne.pathValue δ hp hq c := by
  have h₁ := RelativeCohomologyOne.pathValue_trans_symm δ hp c
  rw [RelativeCohomologyOne.pathValue_eq_toHomologyHom,
    ← loopCycleClass_homotopic (h.hcomp (Path.Homotopic.refl δ.symm)),
    ← RelativeCohomologyOne.pathValue_eq_toHomologyHom _ hp,
    RelativeCohomologyOne.pathValue_trans γ δ.symm hp hq hp] at h₁
  have h₂ := RelativeCohomologyOne.pathValue_trans_symm δ hp c
  rw [RelativeCohomologyOne.pathValue_trans δ δ.symm hp hq hp] at h₂
  exact add_right_cancel (h₁.trans h₂.symm)

section
variable {S T : DecoratedSurface r} {N : DecoratedCobordism S T} {κ : N.Carrier → E3}

/-- What is below in space comes back off the graph. -/
private lemma exists_lowBack (hκ : Continuous κ) (hi : Injective κ)
    (himg : ∀ x ∈ N.graph.image, 0 < κ x 2) :
    ∃ back : C(↥(range κ ∩ lowHalf), N.Complement), ∀ z, κ (back z).1 = z := by
  let Φ := (hκ.isClosedEmbedding hi).isEmbedding.toHomeomorph
  have h : ∀ z : ↥(range κ ∩ lowHalf), κ (Φ.symm ⟨z.1, z.2.1⟩) = z.1 := fun z ↦
    congrArg Subtype.val (Φ.apply_symm_apply ⟨z.1, z.2.1⟩)
  refine ⟨⟨fun z ↦ ⟨Φ.symm ⟨z.1, z.2.1⟩, fun hg ↦ ?_⟩,
    (Φ.symm.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _⟩, h⟩
  exact not_le.2 (himg _ hg) (le_of_eq_of_le (congrArg (fun v : E3 ↦ v 2) (h z)) z.2.2)

end

section
variable {S U : DecoratedSurface r} {C : DecoratedCobordism S U} {B : Set C.Carrier}
  (c : RelativeCohomologyOne C.Complement (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (Subtype.val ⁻¹' B)) (ι : C.Carrier → E3)

/-- Some path below has value zero. -/
private def IsLinked (x y : C.Complement) : Prop :=
  ∃ γ : Path x y, (∀ t, ι (γ t).1 2 ≤ 0) ∧
    ∀ (hx : x.1 ∈ B) (hy : y.1 ∈ B), RelativeCohomologyOne.pathValue γ hx hy c = 0

variable {c ι}

private lemma IsLinked.trans {x y z : C.Complement} (hy : y.1 ∈ B) (h : IsLinked c ι x y)
    (h' : IsLinked c ι y z) : IsLinked c ι x z := by
  obtain ⟨γ, hγ, h0⟩ := h
  obtain ⟨δ, hδ, h0'⟩ := h'
  refine ⟨γ.trans δ, fun t ↦ ?_, fun hx hz ↦ ?_⟩
  · rw [Path.trans_apply]
    split_ifs
    exacts [hγ _, hδ _]
  · rw [RelativeCohomologyOne.pathValue_trans γ δ (s := Subtype.val ⁻¹' B) hx hy hz, h0 hx hy,
      h0' hy hz, add_zero]

private lemma IsLinked.symm {x y : C.Complement} (h : IsLinked c ι x y) : IsLinked c ι y x := by
  obtain ⟨γ, hγ, h0⟩ := h
  refine ⟨γ.symm, fun t ↦ hγ _, fun hy hx ↦ ?_⟩
  have h1 := RelativeCohomologyOne.pathValue_trans_symm γ (s := Subtype.val ⁻¹' B) hx c
  rwa [RelativeCohomologyOne.pathValue_trans γ γ.symm (s := Subtype.val ⁻¹' B) hx hy hx, h0 hx hy,
    zero_add] at h1

/-- Base points of a planar half that are joined below in it are linked in the composite. -/
private lemma isLinked_of_joinedIn {V W : DecoratedSurface r} {N : DecoratedCobordism V W}
    {D : Set E3} {κ : N.Carrier → E3} (hκ : N.IsPlanarIn D κ) {j : N.Carrier → C.Carrier}
    (hj : ∀ x, ι (j x) = κ x) (f : C(N.Complement, C.Complement))
    (hB : MapsTo f (Subtype.val ⁻¹' N.basePoints) (Subtype.val ⁻¹' B))
    (hf : ∀ x, (f x).1 = j x.1) (hc : RelativeCohomologyOne.map f hB c = N.omega)
    {a b : N.Carrier} (ha : a ∈ N.basePoints) (hb : b ∈ N.basePoints)
    (hab : JoinedIn (range κ ∩ lowHalf) (κ a) (κ b)) {x y : C.Complement} (hx : x.1 = j a)
    (hy : y.1 = j b) : IsLinked c ι x y := by
  obtain ⟨hcont, hi, -, -, -, himg, -, hzero⟩ := hκ
  obtain ⟨back, hback⟩ := exists_lowBack hcont.continuous hi fun z hz ↦ (himg z hz).2
  obtain ⟨P, hP⟩ := hab
  let Q : Path (back ⟨κ a, P.source ▸ hP 0⟩) (back ⟨κ b, P.target ▸ hP 1⟩) :=
    { toFun := fun t ↦ back ⟨P t, hP t⟩
      continuous_toFun := back.continuous.comp (P.continuous.subtype_mk _)
      source' := congrArg back (Subtype.ext P.source)
      target' := congrArg back (Subtype.ext P.target) }
  have hQa := hi (hback ⟨κ a, P.source ▸ hP 0⟩)
  have hQb := hi (hback ⟨κ b, P.target ▸ hP 1⟩)
  refine ⟨(Q.map f.continuous).cast (Subtype.ext (hx.trans ((hf _).trans (congrArg j hQa)).symm))
    (Subtype.ext (hy.trans ((hf _).trans (congrArg j hQb)).symm)), fun t ↦ ?_, fun hx' hy' ↦ ?_⟩
  · show ι (f (Q t)).1 2 ≤ 0
    rw [hf, hj]
    exact le_of_eq_of_le (congrArg (fun v : E3 ↦ v 2) (hback ⟨P t, hP t⟩)) (hP t).2
  · have ha' : (back ⟨κ a, P.source ▸ hP 0⟩).1 ∈ N.basePoints := by rw [hQa]; exact ha
    have hb' : (back ⟨κ b, P.target ▸ hP 1⟩).1 ∈ N.basePoints := by rw [hQb]; exact hb
    have h0 := hzero _ _ Q ha' hb' fun t ↦
      le_of_eq_of_le (congrArg (fun v : E3 ↦ v 2) (hback ⟨P t, hP t⟩)) (hP t).2
    rw [← hc, RelativeCohomologyOne.pathValue_map] at h0
    exact Eq.trans (RelativeCohomologyOne.pathValue_congr_apply (s := Subtype.val ⁻¹' B) _ _
      hx' hy' (hB ha') (hB hb') (fun _ ↦ rfl) c) h0

end

namespace IsCollarGluing

variable {S T U : DecoratedSurface r} {M₁ : DecoratedCobordism S T}
  {M₂ : DecoratedCobordism T U} {C : DecoratedCobordism S U}
  {φ : (M₁.bordism.comp M₂.bordism).carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ C.Carrier}
  {ι₁ : M₁.Carrier → E3} {ι₂ : M₂.Carrier → E3} {D₁ D₂ : Set E3}
  (hC : IsCollarGluing M₁ M₂ C φ) (h₁ : M₁.IsPlanarIn D₁ ι₁) (h₂ : M₂.IsPlanarIn D₂ ι₂)
  (hsc : IsSimplyConnected ((D₁ ∪ D₂) ∩ {v : E3 | v 2 ≤ 0}))
  (hj₁ : ∀ p ∈ M₁.basePoints, ι₁ p 2 ≤ 0 → ∃ i,
    JoinedIn (D₁ ∩ {v : E3 | v 2 ≤ 0}) (ι₁ p) (ι₁ (M₁.bordism.outFace (T.basePoint i))))
  (hj₂ : ∀ q ∈ M₂.basePoints, ι₂ q 2 ≤ 0 → ∃ i,
    JoinedIn (D₂ ∩ {v : E3 | v 2 ≤ 0}) (ι₂ q) (ι₂ (M₂.bordism.inFace (T.basePoint i))))
  (hmid : ∀ i j, ι₁ (M₁.bordism.outFace (T.basePoint i)) 2 ≤ 0 →
    ι₁ (M₁.bordism.outFace (T.basePoint j)) 2 ≤ 0 → Relation.ReflTransGen (fun i j ↦
      JoinedIn (D₁ ∩ {v : E3 | v 2 ≤ 0}) (ι₁ (M₁.bordism.outFace (T.basePoint i)))
          (ι₁ (M₁.bordism.outFace (T.basePoint j))) ∨
        JoinedIn (D₂ ∩ {v : E3 | v 2 ≤ 0}) (ι₂ (M₂.bordism.inFace (T.basePoint i)))
          (ι₂ (M₂.bordism.inFace (T.basePoint j)))) i j)
include hC h₁ h₂ hsc hj₁ hj₂ hmid

/-- A map into space that extends those of two planar halves makes their gluing planar in the
union, if the lower half of the union is simply connected and the base points there are joined
below to those of the common surface. -/
theorem isPlanarIn_union {ι : C.Carrier → E3}
    (hl : ∀ p, ι (φ ((M₁.bordism.gluing M₂.bordism).inl p)) = ι₁ p)
    (hr : ∀ q, ι (φ ((M₁.bordism.gluing M₂.bordism).inr q)) = ι₂ q)
    (hι : ContMDiff (collarModel 2) (𝓡 3) ∞ ι) (hi : Injective ι)
    (hd : ∀ x, Injective (differential (collarModel 2) (𝓡 3) ι x))
    (ho : IsOrientationPreserving C.bordism.orientation (standardOrientation 3) ι)
    (hrange : range ι = range ι₁ ∪ range ι₂) : C.IsPlanarIn (D₁ ∪ D₂) ι := by
  have hD₁ := h₁.2.2.2.2.1
  have hD₂ := h₂.2.2.2.2.1
  obtain ⟨-, -, -, -, -, himg₁, hfr₁, -⟩ := id h₁
  obtain ⟨-, -, -, -, -, himg₂, hfr₂, -⟩ := id h₂
  obtain ⟨hpic, -, hstr⟩ := picture_inSpace hC (hι.mdifferentiable (by simp)) hl hr
  have himg : ∀ x ∈ C.graph.image, ι x 1 = 0 ∧ 0 < ι x 2 := fun x hx ↦ by
    obtain ⟨p, hp, e⟩ | ⟨p, hp, e⟩ := hpic.subset ⟨x, hx, rfl⟩
    exacts [e ▸ himg₁ p hp, e ▸ himg₂ p hp]
  refine ⟨hι, hi, hd, ho, by rw [hrange, hD₁, hD₂], himg, fun e t ht ↦ ?_,
    fun p q γ hp hq hγ ↦ ?_⟩
  · -- the framing is that of the halves
    obtain ⟨e', t', ht', -, h⟩ | ⟨e', t', ht', -, h⟩ :=
      hstr.subset ⟨e, t, ht, mem_univ _, rfl⟩
    · obtain ⟨-, hb, hv⟩ := Prod.mk.inj h |>.imp id Prod.mk.inj
      obtain ⟨a, ha, hba⟩ := hfr₁ e' t' ht'
      obtain ⟨u, hu, hva⟩ := hv.subset ⟨1, mem_Ioi.2 one_pos, one_smul ℝ _⟩
      refine ⟨a / u, div_pos ha hu, ?_⟩
      refine ((congrArg (fun x : TangentBundle (𝓡 3) E3 ↦ (x.2 : E3)) hb).trans hba).trans ?_
      rw [← hva, planeFraming_smul, smul_smul, div_mul_cancel₀ a (ne_of_gt hu)]
    · obtain ⟨-, hb, hv⟩ := Prod.mk.inj h |>.imp id Prod.mk.inj
      obtain ⟨a, ha, hba⟩ := hfr₂ e' t' ht'
      obtain ⟨u, hu, hva⟩ := hv.subset ⟨1, mem_Ioi.2 one_pos, one_smul ℝ _⟩
      refine ⟨a / u, div_pos ha hu, ?_⟩
      refine ((congrArg (fun x : TangentBundle (𝓡 3) E3 ↦ (x.2 : E3)) hb).trans hba).trans ?_
      rw [← hva, planeFraming_smul, smul_smul, div_mul_cancel₀ a (ne_of_gt hu)]
  · -- the class below
    obtain ⟨c, ⟨f₁, hB₁, hf₁, e₁⟩, ⟨f₂, hB₂, hf₂, e₂⟩, e₃⟩ := hC.exists_class
    set G := M₁.bordism.gluing M₂.bordism
    rw [← hD₁, ← hD₂] at hsc
    rw [← hD₁] at hj₁ hmid
    rw [← hD₂] at hj₂ hmid
    -- a base point of the common surface below, as a point of the composite
    have hm : ∀ i, ι₁ (M₁.bordism.outFace (T.basePoint i)) 2 ≤ 0 →
        ∃ z : C.Complement, z.1 = φ (G.inl (M₁.bordism.outFace (T.basePoint i))) :=
      fun i hz ↦ ⟨⟨_, fun hg ↦ not_le.2 (hl _ ▸ (himg _ hg).2) hz⟩, rfl⟩
    have hface : ∀ i, φ (G.inl (M₁.bordism.outFace (T.basePoint i))) =
        φ (G.inr (M₂.bordism.inFace (T.basePoint i))) :=
      fun i ↦ congrArg φ (G.inl_collar_zero _)
    -- each base point below is linked to one of the common surface
    have hone : ∀ x : C.Complement, x.1 ∈ C.basePoints → ι x.1 2 ≤ 0 →
        ∃ i, ι₁ (M₁.bordism.outFace (T.basePoint i)) 2 ≤ 0 ∧
          ∀ z : C.Complement, z.1 = φ (G.inl (M₁.bordism.outFace (T.basePoint i))) →
            IsLinked c ι x z := by
      rintro x (⟨_, ⟨k, rfl⟩, hx⟩ | ⟨_, ⟨k, rfl⟩, hx⟩) hlow
      · have hx' : x.1 = φ (G.inl (M₁.bordism.inFace (S.basePoint k))) :=
          hx.symm.trans (hC.inCollar (_, 0))
        obtain ⟨i, hi'⟩ := hj₁ _ (.inl ⟨_, ⟨k, rfl⟩, rfl⟩) (by rwa [← hl, ← hx'])
        exact ⟨i, hi'.target_mem.2, fun z hz ↦ isLinked_of_joinedIn h₁ hl f₁ hB₁ hf₁ e₁
          (.inl ⟨_, ⟨k, rfl⟩, rfl⟩) (.inr ⟨_, ⟨i, rfl⟩, rfl⟩) hi' hx' hz⟩
      · have hx' : x.1 = φ (G.inr (M₂.bordism.outFace (U.basePoint k))) :=
          hx.symm.trans (hC.outCollar (_, 0))
        obtain ⟨i, hi'⟩ := hj₂ _ (.inr ⟨_, ⟨k, rfl⟩, rfl⟩) (by rwa [← hr, ← hx'])
        have he : ι₂ (M₂.bordism.inFace (T.basePoint i)) =
            ι₁ (M₁.bordism.outFace (T.basePoint i)) := by rw [← hr, ← hface, hl]
        exact ⟨i, he ▸ hi'.target_mem.2, fun z hz ↦ isLinked_of_joinedIn h₂ hr f₂ hB₂ hf₂ e₂
          (.inr ⟨_, ⟨k, rfl⟩, rfl⟩) (.inl ⟨_, ⟨i, rfl⟩, rfl⟩) hi' hx' (hz.trans (hface i))⟩
    obtain ⟨i, hzi, hpi⟩ := hone p hp (by simpa using hγ 0)
    obtain ⟨k, hzk, hqk⟩ := hone q hq (by simpa using hγ 1)
    obtain ⟨zi, hzi'⟩ := hm i hzi
    obtain ⟨zk, hzk'⟩ := hm k hzk
    have hmidB : ∀ {z : C.Complement} {l},
        z.1 = φ (G.inl (M₁.bordism.outFace (T.basePoint l))) →
          z.1 ∈ C.basePoints ∪ (φ ∘ G.inl) '' (M₁.bordism.outFace '' range T.basePoint) :=
      fun {z l} e ↦ .inr ⟨_, ⟨_, ⟨l, rfl⟩, rfl⟩, e.symm⟩
    have hlink : ∀ k, Relation.ReflTransGen (fun i j ↦
        JoinedIn (range ι₁ ∩ {v : E3 | v 2 ≤ 0}) (ι₁ (M₁.bordism.outFace (T.basePoint i)))
            (ι₁ (M₁.bordism.outFace (T.basePoint j))) ∨
          JoinedIn (range ι₂ ∩ {v : E3 | v 2 ≤ 0}) (ι₂ (M₂.bordism.inFace (T.basePoint i)))
            (ι₂ (M₂.bordism.inFace (T.basePoint j)))) i k →
        ι₁ (M₁.bordism.outFace (T.basePoint k)) 2 ≤ 0 ∧
          ∀ z : C.Complement, z.1 = φ (G.inl (M₁.bordism.outFace (T.basePoint k))) →
            IsLinked c ι zi z := fun k h ↦ by
      induction h with
      | refl =>
        refine ⟨hzi, fun z hz ↦ ?_⟩
        obtain rfl : z = zi := Subtype.ext (hz.trans hzi'.symm)
        refine ⟨Path.refl _, fun t ↦ ?_, fun hx _ ↦ ?_⟩
        · show ι z.1 2 ≤ 0
          rw [hz, hl]
          exact hzi
        · refine (pathValue_eq_of_homotopic
            (Nonempty.intro (Path.Homotopy.reflTransSymm (Path.refl z))) hx hx c).trans ?_
          exact RelativeCohomologyOne.pathValue_trans_symm (Path.refl z) hx c
      | @tail j l _ h ih =>
        obtain ⟨zj, hzj⟩ := hm j ih.1
        have he : ∀ m, ι₂ (M₂.bordism.inFace (T.basePoint m)) =
            ι₁ (M₁.bordism.outFace (T.basePoint m)) := fun m ↦ by rw [← hr, ← hface, hl]
        refine ⟨h.elim (fun h ↦ h.target_mem.2) fun h ↦ he l ▸ h.target_mem.2, fun z hz ↦ ?_⟩
        refine (ih.2 zj hzj).trans (hmidB hzj) ?_
        rcases h with h | h
        · exact isLinked_of_joinedIn h₁ hl f₁ hB₁ hf₁ e₁ (.inr ⟨_, ⟨j, rfl⟩, rfl⟩)
            (.inr ⟨_, ⟨l, rfl⟩, rfl⟩) h hzj hz
        · exact isLinked_of_joinedIn h₂ hr f₂ hB₂ hf₂ e₂ (.inl ⟨_, ⟨j, rfl⟩, rfl⟩)
            (.inl ⟨_, ⟨l, rfl⟩, rfl⟩) h (hzj.trans (hface j)) (hz.trans (hface l))
    have hik : IsLinked c ι zi zk := (hlink k (hmid i k hzi hzk)).2 zk hzk'
    obtain ⟨δ, hδ, h0⟩ :=
      ((hpi zi hzi').trans (hmidB hzi') hik).trans (hmidB hzk') (hqk zk hzk').symm
    -- two paths below with the same ends are homotopic off the graph
    obtain ⟨back, hback⟩ := exists_lowBack hι.continuous hi fun x hx ↦ (himg x hx).2
    have hL : range ι ∩ lowHalf = (range ι₁ ∪ range ι₂) ∩ lowHalf := by rw [hrange]
    have := (hL ▸ hsc : IsSimplyConnected (range ι ∩ lowHalf)).simplyConnectedSpace
    let lift : ∀ ε : Path p q, (∀ t, ι (ε t).1 2 ≤ 0) →
        Path (⟨ι p.1, ⟨p.1, rfl⟩, by simpa using hγ 0⟩ : ↥(range ι ∩ lowHalf))
          ⟨ι q.1, ⟨q.1, rfl⟩, by simpa using hγ 1⟩ := fun ε hε ↦
      { toFun := fun t ↦ ⟨ι (ε t).1, ⟨_, rfl⟩, hε t⟩
        continuous_toFun :=
          (hι.continuous.comp (continuous_subtype_val.comp ε.continuous)).subtype_mk _
        source' := Subtype.ext (congrArg (fun z : C.Complement ↦ ι z.1) ε.source)
        target' := Subtype.ext (congrArg (fun z : C.Complement ↦ ι z.1) ε.target) }
    have hbk : ∀ (ε : Path p q) (hε : ∀ t, ι (ε t).1 2 ≤ 0) t, back (lift ε hε t) = ε t :=
      fun ε hε t ↦ Subtype.ext (hi (hback _))
    have hom := (SimplyConnectedSpace.paths_homotopic (lift γ hγ) (lift δ hδ)).map back
    have hBp : ∀ {x : C.Complement}, x.1 ∈ C.basePoints →
        ∀ ε : ↥(range ι ∩ lowHalf), ι x.1 = ε.1 → (back ε).1 ∈
          C.basePoints ∪ (φ ∘ G.inl) '' (M₁.bordism.outFace '' range T.basePoint) :=
      fun {x} hx ε he ↦ .inl (hi ((hback ε).trans he.symm) ▸ hx)
    rw [← e₃]
    refine (RelativeCohomologyOne.pathValue_map _ _ γ _ _ c).trans ?_
    refine Eq.trans ?_ (h0 (.inl hp) (.inl hq))
    refine (RelativeCohomologyOne.pathValue_congr_apply _ ((lift γ hγ).map back.continuous) _ _
      (hBp hp _ rfl) (hBp hq _ rfl) (fun t ↦ (hbk γ hγ t).symm) c).trans ?_
    rw [pathValue_eq_of_homotopic hom (hBp hp _ rfl) (hBp hq _ rfl) c]
    exact RelativeCohomologyOne.pathValue_congr_apply _ _ _ _ _ _ (fun t ↦ hbk δ hδ t) c

/-- A gluing along collars of two planar cobordisms that fit smoothly along their common surface
is planar in the union by a map that extends theirs, if the lower half of the union is simply
connected and the base points there are joined below to those of the common surface. -/
theorem exists_isPlanarIn_union (hmeet : ∀ p q, ι₁ p = ι₂ q → ∃ y, p = M₁.bordism.outFace y)
    {σ : T.surface.carrier × ℝ → E3}
    (hσ : ∀ y, ContMDiffAt ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ σ (y, 0))
    (hσ₁ : ∀ y, ∀ᶠ p in 𝓝 (y, (0 : EuclideanHalfSpace 1)),
      ι₁ (M₁.bordism.outCollar p) = σ (p.1, -halfLineCoord p.2))
    (hσ₂ : ∀ y, ∀ᶠ p in 𝓝 (y, (0 : EuclideanHalfSpace 1)),
      ι₂ (M₂.bordism.inCollar p) = σ (p.1, halfLineCoord p.2)) :
    ∃ ι : C.Carrier → E3, (∀ p, ι (φ ((M₁.bordism.gluing M₂.bordism).inl p)) = ι₁ p) ∧
      (∀ q, ι (φ ((M₁.bordism.gluing M₂.bordism).inr q)) = ι₂ q) ∧
      C.IsPlanarIn (D₁ ∪ D₂) ι := by
  obtain ⟨s₁, i₁, d₁, o₁, -⟩ := id h₁
  obtain ⟨s₂, i₂, d₂, o₂, -⟩ := id h₂
  obtain ⟨ι, hl, hr, hι, hi, hd, ho, hrange⟩ :=
    exists_inSpace hC s₁ i₁ d₁ o₁ s₂ i₂ d₂ o₂ hmeet hσ hσ₁ hσ₂
  exact ⟨ι, hl, hr, isPlanarIn_union hC h₁ h₂ hsc hj₁ hj₂ hmid hl hr hι hi hd ho hrange⟩

end IsCollarGluing

end Canon.DecoratedCobordism

end
