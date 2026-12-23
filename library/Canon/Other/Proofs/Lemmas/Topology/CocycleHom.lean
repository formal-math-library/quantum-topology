import Canon.Other.Proofs.Lemmas.FiniteGauge.PathClasses
import Canon.Other.Proofs.Lemmas.Topology.LocalSystem
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Topology.Connected.LocallyPathConnected

/-!
# Gluing values on paths over an open cover

Values in a group on the path classes of each member of an open cover, multiplicative under
concatenation and agreeing on paths that two members share, extend to all path classes of the
space. In particular they give homomorphisms of the fundamental group. The members need not be
simply connected and their intersections need not be connected, only semilocally simply
connected.

## Main results

* `Canon.exists_pathValue_of_cover`: the extension; it is unique by
  `Canon.PathClass.induction_of_local`.
* `Canon.exists_pathValue_of_two_open`: the case of two open sets.
* `Canon.exists_pathValue_of_hom`: values on paths with a given homomorphism at one point and
  given values on a family of paths from it.
-/

noncomputable section

open Set Topology CategoryTheory TopologicalSpace
open scoped unitInterval
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient (mk)

namespace Canon

variable {X : Type*} [TopologicalSpace X] {ι : Type*} {G : Type*} [Group G]

/-- A member of the refinement: a path connected open subset of one member of the cover with a
point, whose loops are null-homotopic in that member. -/
private structure SmallSet (U : ι → Set X) where
  index : ι
  opens : Opens X
  isPathConnected : IsPathConnected (opens : Set X)
  subset : (opens : Set X) ⊆ U index
  centre : X
  centre_mem : centre ∈ opens
  loops : ∀ (a : U index) (l : Path a a), (∀ t, (l t : X) ∈ opens) → l.Homotopic (Path.refl a)

namespace SmallSet

variable {U : ι → Set X}

private instance : Preorder (SmallSet U) := Preorder.lift SmallSet.opens

private lemma exists_of_mem [LocallyPathConnectedSpace X] (hU : ∀ i, IsOpen (U i))
    (hsmall : ∀ i (x : U i), ∃ V ∈ 𝓝 x, ∀ (a : U i) (l : Path a a), (∀ t, l t ∈ V) →
      l.Homotopic (Path.refl a))
    {i : ι} {x : X} (hx : x ∈ U i) {W : Set X} (hW : W ∈ 𝓝 x) :
    ∃ j : SmallSet U, j.index = i ∧ x ∈ j.opens ∧ (j.opens : Set X) ⊆ W := by
  obtain ⟨V, hV, hloops⟩ := hsmall i ⟨x, hx⟩
  have hmem : Subtype.val '' V ∩ W ∈ 𝓝 x :=
    Filter.inter_mem ((hU i).isOpenMap_subtype_val.image_mem_nhds hV) hW
  obtain ⟨O, hO, hOo, hxO⟩ := mem_nhds_iff.1 hmem
  refine ⟨⟨i, ⟨pathComponentIn O x, hOo.pathComponentIn x⟩,
    isPathConnected_pathComponentIn hxO, fun y hy => ?_, x, mem_pathComponentIn_self hxO,
    fun a l hl => hloops a l fun t => ?_⟩, rfl, mem_pathComponentIn_self hxO, fun y hy => ?_⟩
  · obtain ⟨z, -, rfl⟩ := (hO (pathComponentIn_subset hy)).1
    exact z.2
  · obtain ⟨z, hz, hzl⟩ := (hO (pathComponentIn_subset (hl t))).1
    exact Subtype.ext hzl ▸ hz
  · exact (hO (pathComponentIn_subset hy)).2

variable (j : SmallSet U)

/-- A path from the centre inside the small set. -/
private def spoke {x : X} (hx : x ∈ j.opens) :
    Path (⟨j.centre, j.subset j.centre_mem⟩ : U j.index) ⟨x, j.subset hx⟩ where
  toFun t := ⟨(j.isPathConnected.joinedIn _ j.centre_mem _ hx).somePath t,
    j.subset ((j.isPathConnected.joinedIn _ j.centre_mem _ hx).somePath_mem t)⟩
  source' := Subtype.ext (by simp)
  target' := Subtype.ext (by simp)

private lemma spoke_mem {x : X} (hx : x ∈ j.opens) (t : I) : (j.spoke hx t : X) ∈ j.opens :=
  (j.isPathConnected.joinedIn _ j.centre_mem _ hx).somePath_mem t

private lemma mk_eq_of_mem {a b : U j.index} (p q : Path a b) (hp : ∀ t, (p t : X) ∈ j.opens)
    (hq : ∀ t, (q t : X) ∈ j.opens) :
      Path.Homotopic.Quotient.mk p = Path.Homotopic.Quotient.mk q := by
  have h : Path.Homotopic.Quotient.mk (p.trans q.symm) = Path.Homotopic.Quotient.mk
      (Path.refl a) := by
    refine Path.Homotopic.Quotient.eq.2 (j.loops a _ fun t => ?_)
    rw [Path.trans_apply]
    split_ifs
    · exact hp _
    · exact hq _
  calc Path.Homotopic.Quotient.mk p = ((Path.Homotopic.Quotient.mk p).trans
    (Path.Homotopic.Quotient.mk q).symm).trans (Path.Homotopic.Quotient.mk q) := by
        simp [Path.Homotopic.Quotient.trans_assoc]
    _ = Path.Homotopic.Quotient.mk q := by
        rw [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans, h,
          Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.refl_trans]

end SmallSet

/-- Values on the path classes of the members of an open cover that agree on shared paths extend
to the path classes of the space. -/
theorem exists_pathValue_of_cover [LocallyPathConnectedSpace X] {U : ι → Set X}
    (hU : ∀ i, IsOpen (U i)) (hcov : ∀ x, ∃ i, x ∈ U i)
    (hsmall : ∀ i (x : U i), ∃ V ∈ 𝓝 x, ∀ (a : U i) (l : Path a a), (∀ t, l t ∈ V) →
      l.Homotopic (Path.refl a))
    (Φ : ∀ i (a b : U i), Quotient a b → G)
    (hΦ : ∀ i (a b c : U i) (γ : Quotient a b) (δ : Quotient b c),
      Φ i a c (γ.trans δ) = Φ i b c δ * Φ i a b γ)
    (hagree : ∀ i k (a b : U i) (a' b' : U k) (p : Path a b) (q : Path a' b'),
      (∀ t, (p t : X) = q t) → Φ i a b (mk p) = Φ k a' b' (mk q)) :
    ∃ Ψ : ∀ a b : X, Quotient a b → G,
      (∀ (a b c : X) (γ : Quotient a b) (δ : Quotient b c),
        Ψ a c (γ.trans δ) = Ψ b c δ * Ψ a b γ) ∧
      ∀ i (a b : U i) (γ : Quotient a b),
        Ψ a b (γ.map ⟨Subtype.val, continuous_subtype_val⟩) = Φ i a b γ := by
  classical
  let B : SmallSet U → Opens X := SmallSet.opens
  have hB : IsDownDirectedCover B :=
    { covers := fun x => by
        obtain ⟨i, hi⟩ := hcov x
        obtain ⟨j, -, hj, -⟩ := SmallSet.exists_of_mem hU hsmall hi Filter.univ_mem
        exact ⟨j, hj⟩
      directed := fun j k x hj hk => by
        obtain ⟨l, -, hl, hsub⟩ := SmallSet.exists_of_mem hU hsmall (j.subset hj)
          (Filter.inter_mem (j.opens.isOpen.mem_nhds hj) (k.opens.isOpen.mem_nhds hk))
        exact ⟨l, fun y hy => (hsub hy).1, fun y hy => (hsub hy).2, hl⟩ }
  -- the value from the centre of a small set
  let g : ∀ (j : SmallSet U) {x : X}, x ∈ j.opens → G := fun j x hx =>
    Φ j.index _ _ (mk (j.spoke hx))
  have hstep : ∀ (j : SmallSet U) (a b : U j.index) (p : Path a b)
      (hp : ∀ t, (p t : X) ∈ j.opens) (ha : (a : X) ∈ j.opens) (hb : (b : X) ∈ j.opens),
      Φ j.index a b (mk p) * g j ha = g j hb := by
    intro j a b p hp ha hb
    show _ * Φ j.index _ _ (mk (j.spoke ha)) = Φ j.index _ _ (mk (j.spoke hb))
    rw [← hΦ, ← Path.Homotopic.Quotient.mk_trans,
      j.mk_eq_of_mem _ (j.spoke hb) (fun t => ?_) (j.spoke_mem hb)]
    rw [Path.trans_apply]
    split_ifs
    · exact j.spoke_mem ha _
    · exact hp _
  -- the diagram: from the centre of a smaller set to that of a larger one
  have hle : ∀ {j k : SmallSet U} (h : j ≤ k) {x : X} (hx : x ∈ j.opens),
      g j hx * g k (h j.centre_mem) = g k (h hx) := by
    intro j k h x hx
    let q : Path (⟨j.centre, k.subset (h j.centre_mem)⟩ : U k.index) ⟨x, k.subset (h hx)⟩ :=
      { toFun := fun t => ⟨(j.spoke hx t : X), k.subset (h (j.spoke_mem hx t))⟩
        source' := Subtype.ext (by simp)
        target' := Subtype.ext (by simp) }
    have hq : g j hx = Φ k.index _ _ (mk q) := hagree _ _ _ _ _ _ _ _ fun t => rfl
    rw [hq]
    exact hstep k _ _ q (fun t => h (j.spoke_mem hx t)) _ _
  have hself : ∀ j : SmallSet U, g j j.centre_mem = 1 := fun j =>
    mul_eq_left.1 (hle (le_refl j) j.centre_mem)
  let L : SmallSet U ⥤ SingleObj G :=
    { obj := fun _ => SingleObj.star G
      map := fun {j k} h => (g k (leOfHom h j.centre_mem))⁻¹
      map_id := fun j => inv_eq_one.2 (hself j)
      map_comp := fun {j k l} h h' => by
        show (g l (leOfHom (h ≫ h') j.centre_mem))⁻¹ =
          (g l (leOfHom h' k.centre_mem))⁻¹ * (g k (leOfHom h j.centre_mem))⁻¹
        rw [← mul_inv_rev, hle (leOfHom h') (leOfHom h j.centre_mem)] }
  have : ∀ {j k : SmallSet U} (h : j ⟶ k), IsIso (L.map h) := fun h => inferInstance
  let E := LocalSystemExtension.extend L hB
  -- germs, corrected by the value from the centre of the chosen set
  let k : X → SmallSet U := fun x => (hB.covers x).choose
  have hk : ∀ x, x ∈ (k x).opens := fun x => (hB.covers x).choose_spec
  have hkey : ∀ (j : SmallSet U) (x : X) (hx : x ∈ j.opens),
      g (k x) (hk x) * (E.germ j x hx).hom = g j hx := by
    intro j x hx
    obtain ⟨l, hlj, hlk, hl⟩ := hB.directed hx (hk x)
    have h := LocalSystemExtension.map_comparison L hB hx (hk x) hlj hlk hl
    rw [SingleObj.comp_as_mul] at h
    rw [show (E.germ j x hx).hom = (LocalSystemExtension.comparison L hB hx (hk x)).hom from rfl,
      eq_mul_inv_of_mul_eq h]
    show g (k x) (hk x) * ((g (k x) (hlk l.centre_mem))⁻¹ * ((g j (hlj l.centre_mem))⁻¹)⁻¹) = _
    rw [← mul_assoc, ← hle hlk hl, ← hle hlj hl]
    group
  let Ψ : ∀ a b : X, Quotient a b → G := fun a b γ =>
    g (k b) (hk b) * E.functor.map (X := ⟨a⟩) (Y := ⟨b⟩) γ * (g (k a) (hk a))⁻¹
  have hΨ : ∀ (a b c : X) (γ : Quotient a b) (δ : Quotient b c),
      Ψ a c (γ.trans δ) = Ψ b c δ * Ψ a b γ := by
    intro a b c γ δ
    have h := E.functor.map_comp (X := ⟨a⟩) (Y := ⟨b⟩) (Z := ⟨c⟩) γ δ
    show g (k c) (hk c) * E.functor.map (X := ⟨a⟩) (Y := ⟨c⟩) (γ.trans δ) * _ = _
    rw [show E.functor.map (X := ⟨a⟩) (Y := ⟨c⟩) (γ.trans δ) =
      E.functor.map (X := ⟨b⟩) (Y := ⟨c⟩) δ * E.functor.map (X := ⟨a⟩) (Y := ⟨b⟩) γ from h]
    simp only [Ψ]
    group
  refine ⟨Ψ, hΨ, fun i a b γ => ?_⟩
  refine PathClass.induction_of_local (X := U i)
    (U := fun j : {j : SmallSet U // j.index = i} => Subtype.val ⁻¹' (j.1.opens : Set X))
    (fun j => j.1.opens.isOpen.preimage continuous_subtype_val) (fun y => ?_)
    (R := fun a b γ => Ψ a b (γ.map ⟨Subtype.val, continuous_subtype_val⟩) = Φ i a b γ)
    (fun a b c p q hp hq => ?_) (fun j a b p hp => ?_) γ
  · obtain ⟨j, hj, hy, -⟩ := SmallSet.exists_of_mem hU hsmall y.2 Filter.univ_mem
    exact ⟨⟨j, hj⟩, hy⟩
  · induction p using Path.Homotopic.Quotient.ind with | mk p => ?_
    induction q using Path.Homotopic.Quotient.ind with | mk q => ?_
    rw [← Path.Homotopic.Quotient.mk_map] at hp hq
    rw [hΦ, ← hp, ← hq, ← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_map,
      Path.map_trans, Path.Homotopic.Quotient.mk_trans]
    exact hΨ _ _ _ _ _
  · obtain ⟨j, rfl⟩ := j
    have hmem : ∀ t, (p t : X) ∈ j.opens := fun t => hp ⟨t, rfl⟩
    have ha : (a : X) ∈ j.opens := by simpa using hmem 0
    have hb : (b : X) ∈ j.opens := by simpa using hmem 1
    have h := E.germ_map j (p.map continuous_subtype_val) ha hb hmem
    rw [SingleObj.comp_as_mul] at h
    rw [← Path.Homotopic.Quotient.mk_map]
    show g (k b) (hk b) *
      E.functor.map (X := ⟨(a : X)⟩) (Y := ⟨(b : X)⟩) (mk (p.map continuous_subtype_val)) *
        (g (k a) (hk a))⁻¹ = _
    rw [eq_mul_inv_of_mul_eq h, ← mul_assoc, hkey j _ hb, mul_assoc, ← mul_inv_rev, hkey j _ ha,
      mul_inv_eq_iff_eq_mul]
    exact (hstep j a b p hmem ha hb).symm

/-- Values on the path classes of two open sets covering the space that agree on the paths in
their intersection extend to the path classes of the space. -/
theorem exists_pathValue_of_two_open [LocallyPathConnectedSpace X] {A B : Set X} (hA : IsOpen A)
    (hB : IsOpen B) (hcov : ∀ x, x ∈ A ∨ x ∈ B)
    (hsA : ∀ x : A, ∃ V ∈ 𝓝 x, ∀ (a : A) (l : Path a a), (∀ t, l t ∈ V) →
      l.Homotopic (Path.refl a))
    (hsB : ∀ x : B, ∃ V ∈ 𝓝 x, ∀ (a : B) (l : Path a a), (∀ t, l t ∈ V) →
      l.Homotopic (Path.refl a))
    (Φ : ∀ a b : A, Quotient a b → G)
    (hΦ : ∀ (a b c : A) (γ : Quotient a b) (δ : Quotient b c),
      Φ a c (γ.trans δ) = Φ b c δ * Φ a b γ)
    (Φ' : ∀ a b : B, Quotient a b → G)
    (hΦ' : ∀ (a b c : B) (γ : Quotient a b) (δ : Quotient b c),
      Φ' a c (γ.trans δ) = Φ' b c δ * Φ' a b γ)
    (hagree : ∀ (a b : A) (a' b' : B) (p : Path a b) (q : Path a' b'),
      (∀ t, (p t : X) = q t) → Φ a b (mk p) = Φ' a' b' (mk q)) :
    ∃ Ψ : ∀ a b : X, Quotient a b → G,
      (∀ (a b c : X) (γ : Quotient a b) (δ : Quotient b c),
        Ψ a c (γ.trans δ) = Ψ b c δ * Ψ a b γ) ∧
      (∀ (a b : A) (γ : Quotient a b),
        Ψ a b (γ.map ⟨Subtype.val, continuous_subtype_val⟩) = Φ a b γ) ∧
      ∀ (a b : B) (γ : Quotient a b),
        Ψ a b (γ.map ⟨Subtype.val, continuous_subtype_val⟩) = Φ' a b γ := by
  let U : Bool → Set X := fun i => match i with | true => A | false => B
  have hsame : ∀ {S : Set X} (Φ₀ : ∀ a b : S, Quotient a b → G) (a b a' b' : S) (p : Path a b)
      (q : Path a' b'), (∀ t, (p t : X) = q t) → Φ₀ a b (mk p) = Φ₀ a' b' (mk q) := by
    intro S Φ₀ a b a' b' p q h
    obtain rfl : a = a' := Subtype.ext (by simpa using h 0)
    obtain rfl : b = b' := Subtype.ext (by simpa using h 1)
    rw [show p = q from Path.ext (funext fun t => Subtype.ext (h t))]
  obtain ⟨Ψ, h₁, h₂⟩ := exists_pathValue_of_cover (U := U)
    (fun i => match i with | true => hA | false => hB)
    (fun x => (hcov x).elim (fun h => ⟨true, h⟩) fun h => ⟨false, h⟩)
    (fun i => match i with | true => hsA | false => hsB)
    (fun i => match i with | true => Φ | false => Φ')
    (fun i => match i with | true => hΦ | false => hΦ')
    (fun i k => match i, k with
      | true, true => hsame Φ
      | true, false => hagree
      | false, true => fun a b a' b' p q h => (hagree a' b' a b q p fun t => (h t).symm).symm
      | false, false => hsame Φ')
  exact ⟨Ψ, h₁, h₂ true, h₂ false⟩

/-- A homomorphism of the fundamental group at a point and values for a family of paths from it
give values on all path classes of a path connected space. -/
theorem exists_pathValue_of_hom {x₀ : X} (ψ : FundamentalGroup X x₀ →* G) (τ : ∀ x, Path x₀ x)
    (h : X → G) :
    ∃ Φ : ∀ a b : X, Quotient a b → G,
      (∀ (a b c : X) (γ : Quotient a b) (δ : Quotient b c),
        Φ a c (γ.trans δ) = Φ b c δ * Φ a b γ) ∧
      ∀ (a b : X) (γ : Quotient a b), Φ a b γ = h b *
        ψ (FundamentalGroup.fromPath (((mk (τ a)).trans γ).trans (mk (τ b)).symm)) * (h a)⁻¹ := by
  refine ⟨fun a b γ => h b *
    ψ (FundamentalGroup.fromPath (((mk (τ a)).trans γ).trans (mk (τ b)).symm)) * (h a)⁻¹,
    fun a b c γ δ => ?_, fun a b γ => rfl⟩
  have e : ((mk (τ a)).trans (γ.trans δ)).trans (mk (τ c)).symm =
      (((mk (τ a)).trans γ).trans (mk (τ b)).symm).trans
        (((mk (τ b)).trans δ).trans (mk (τ c)).symm) := by
    simp only [Path.Homotopic.Quotient.trans_assoc]
    rw [← Path.Homotopic.Quotient.trans_assoc (mk (τ b)).symm]
    simp
  dsimp only
  rw [e, ← FundamentalGroup.mul_def, map_mul]
  group

end Canon

end
