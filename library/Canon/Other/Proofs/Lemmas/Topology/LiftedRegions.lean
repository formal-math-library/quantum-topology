import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.LabellingOps
import Canon.Other.Proofs.Lemmas.Topology.PathClassCast
import Canon.Other.Proofs.Lemmas.Topology.RegionLabels
import Canon.Other.Proofs.Lemmas.Topology.UniversalCover
import Canon.Other.Proofs.Manifold.Aspherical

/-!
# Labels of a cut space separate the lifted regions

A closed set is labelled by the edges of a tree and its complement by the vertices, the ends of
an edge on either side, and points of the set with one edge are joined in it. Then two classes of
paths from the base point to points of the complement have one label only if they differ by a
path in the complement. So the classes of one side of a cut are those of the whole space that keep
the label: an isomorphism that respects the labels restricts to the sides.

## Main definitions

* `Canon.Labelling.HasSides`

## Main results

* `Canon.Labelling.exists_path_of_eq`
-/

noncomputable section

open Set Filter Topology
open scoped unitInterval

namespace Canon

open Path

variable {X : Type*} [TopologicalSpace X] {x₀ : X} {V : Type*}
  {actV : FundamentalGroup X x₀ → V → V} {actE : FundamentalGroup X x₀ → V × V → V × V}
  {S : Set X}

/-- Near each point of the labelled set lie two path connected halves off it, in a set in which
paths with common ends are homotopic, and their labels are the ends of the edge of the point. -/
def Labelling.HasSides (Lc : Labelling actV Sᶜ) (Ls : Labelling actE S) : Prop :=
  ∀ x (hx : x ∈ S), ∃ O : Set X, IsOpen O ∧ x ∈ O ∧ IsPathConnected O ∧
    (∀ (a b : X) (η η' : Path a b), (∀ t, η t ∈ O) → (∀ t, η' t ∈ O) → η.Homotopic η') ∧
    (∀ y ∈ O ∩ S, JoinedIn (O ∩ S) x y) ∧
    ∃ A B : Set X, O ⊆ S ∪ A ∪ B ∧
      (IsPathConnected A ∧ A ⊆ O \ S ∧ x ∈ closure A ∧
        ∀ y ∈ A, ∀ (hy : y ∈ Sᶜ) (η : Path x y), (∀ t, η t ∈ O) → ∀ q,
          Lc.toFun y hy (q.trans (.mk η)) = (Ls.toFun x hx q).1) ∧
      (IsPathConnected B ∧ B ⊆ O \ S ∧ x ∈ closure B ∧
        ∀ y ∈ B, ∀ (hy : y ∈ Sᶜ) (η : Path x y), (∀ t, η t ∈ O) → ∀ q,
          Lc.toFun y hy (q.trans (.mk η)) = (Ls.toFun x hx q).2)

/-- An initial segment stays in the range of the path. -/
private theorem initialSegment_mem {Y : Type*} [TopologicalSpace Y] {a b : Y} (η : Path a b)
    (t s : I) : initialSegment η t s ∈ range η := by
  have h : (η.subpath 0 t) s ∈ range (η.subpath 0 t) := mem_range_self s
  rw [Path.range_subpath] at h
  exact image_subset_range _ _ h

/-- Two classes with the same vertex label differ by a path in the complement. -/
theorem Labelling.exists_path_of_eq [LocallyPathConnectedSpace X] {W : Type*} [TopologicalSpace W]
    {p : W → X} (hp : IsUniversalCover p) {T : SimpleGraph V} (hT : T.IsTree) (hS : IsClosed S)
    {Lc : Labelling actV Sᶜ} {Ls : Labelling actE S}
    (hadj : ∀ x hx q, T.Adj (Ls.toFun x hx q).1 (Ls.toFun x hx q).2)
    (hsides : Lc.HasSides Ls)
    (hfibre : ∀ x (hx : x ∈ S) q y (hy : y ∈ S) q',
      s((Ls.toFun y hy q').1, (Ls.toFun y hy q').2) =
          s((Ls.toFun x hx q).1, (Ls.toFun x hx q).2) →
        ∃ η : Path x y, (∀ t, η t ∈ S) ∧ q' = q.trans (.mk η))
    {x : X} (hx : x ∈ Sᶜ) (q : Homotopic.Quotient x₀ x) {y : X} (hy : y ∈ Sᶜ)
    (q' : Homotopic.Quotient x₀ y) (heq : Lc.toFun x hx q = Lc.toFun y hy q') :
    ∃ η : Path x y, (∀ t, η t ∈ Sᶜ) ∧ q' = q.trans (.mk η) := by
  classical
  have hpc := hp.isCoveringMap
  have := hp.simplyConnectedSpace
  have : LocallyPathConnectedSpace W :=
    locallyPathConnectedSpace_of_isLocalHomeomorph hpc.isLocalHomeomorph
  obtain ⟨root⟩ := hT.1.nonempty
  obtain ⟨w₀, hw₀⟩ := hp.surjective x₀
  subst hw₀
  -- the class of the projected paths from the base point to a point upstairs
  let cl : ∀ w, Homotopic.Quotient (p w₀) (p w) := fun w =>
    (Homotopic.Quotient.mk (PathConnectedSpace.somePath w₀ w)).map ⟨p, hpc.continuous⟩
  have hcl : ∀ {w w'} (η : Path w w'),
      cl w' = (cl w).trans (.mk (η.map hpc.continuous)) := fun {w w'} η => by
    simp only [cl]
    rw [← Homotopic.Quotient.mk_map, ← Homotopic.Quotient.mk_map, ← Homotopic.Quotient.mk_trans,
      ← Path.map_trans, Homotopic.Quotient.eq]
    exact (SimplyConnectedSpace.paths_homotopic _ _).map ⟨p, hpc.continuous⟩
  have hlift : ∀ (w : W) {x' : X} (η : Path (p w) x'), ∃ (w' : W) (_ : p w' = x') (Γ : Path w w'),
      ∀ t, p (Γ t) = η t := fun w x' η => by
    set Γ := hpc.liftPath η.toContinuousMap w η.source
    have hΓ : ∀ t, p (Γ t) = η t := fun t => congrFun (hpc.liftPath_lifts ..) t
    exact ⟨Γ 1, (hΓ 1).trans η.target, ⟨Γ, hpc.liftPath_zero .., rfl⟩, hΓ⟩
  have huniq : ∀ {w w₁ w₂ : W} (Γ₁ : Path w w₁) (Γ₂ : Path w w₂) (h : p w₂ = p w₁),
      ((Γ₂.map hpc.continuous).cast rfl h.symm).Homotopic (Γ₁.map hpc.continuous) → w₂ = w₁ :=
    fun {w w₁ w₂} Γ₁ Γ₂ h hh => by
    have e₁ := hpc.liftPath_apply_one_eq_of_homotopicRel hh w
      (by simp) (by simp)
    rw [← (hpc.eq_liftPath_iff' (Γ := Γ₂.toContinuousMap) _).2 ⟨rfl, Γ₂.source⟩,
      ← (hpc.eq_liftPath_iff' (Γ := Γ₁.toContinuousMap) _).2 ⟨rfl, Γ₁.source⟩] at e₁
    exact (Γ₂.target.symm.trans e₁).trans Γ₁.target
  have hinj : ∀ {w₁ w₂ : W} (h : p w₂ = p w₁),
      (cl w₂).cast rfl h.symm = cl w₁ → w₂ = w₁ := fun {w₁ w₂} h hh => by
    refine huniq (PathConnectedSpace.somePath w₀ w₁) (PathConnectedSpace.somePath w₀ w₂) h ?_
    rw [← Homotopic.Quotient.eq]
    exact hh
  have hall : ∀ {x' : X} (r : Homotopic.Quotient (p w₀) x'),
      ∃ (w : W) (h : p w = x'), (cl w).cast rfl h.symm = r := fun {x'} r => by
    induction r using Homotopic.Quotient.ind with | mk γ => ?_
    obtain ⟨w, h, Γ, hΓ⟩ := hlift w₀ γ
    refine ⟨w, h, ?_⟩
    subst h
    show cl w = _
    rw [show γ = Γ.map hpc.continuous from Path.ext (funext fun t => (hΓ t).symm)]
    simp only [cl]
    rw [← Homotopic.Quotient.mk_map, Homotopic.Quotient.eq]
    exact (SimplyConnectedSpace.paths_homotopic _ _).map ⟨p, hpc.continuous⟩
  let lab : W → V := fun w => if h : p w ∈ S then root else Lc.toFun (p w) h (cl w)
  let edge : W → V × V := fun w =>
    if h : p w ∈ S then Ls.toFun (p w) h (cl w) else (root, root)
  have hlab : ∀ {w} (h : p w ∈ Sᶜ), lab w = Lc.toFun (p w) h (cl w) := fun h => dif_neg h
  have hedge : ∀ {w} (h : p w ∈ S), edge w = Ls.toFun (p w) h (cl w) := fun h => dif_pos h
  have hSc : IsOpen (p ⁻¹' Sᶜ) := hS.isOpen_compl.preimage hpc.continuous
  have R : IsRegionLabelling T (p ⁻¹' S) lab edge := by
    refine ⟨hT, hS.preimage hpc.continuous, fun w hw => ?_, fun w hw => ?_, fun w hw => ?_,
      fun w hw => ?_⟩
    · filter_upwards [(hSc.pathComponentIn w).mem_nhds (mem_pathComponentIn_self hw)] with z hz
      obtain ⟨Γ, hΓ⟩ := hz
      rw [hlab (show p z ∈ Sᶜ from Γ.target ▸ hΓ 1), hlab (show p w ∈ Sᶜ from hw), hcl Γ]
      exact Lc.map_path _ _ _ _ _ _ hΓ
    · rw [hedge hw]
      exact hadj _ _ _
    · -- a small set upstairs is a copy of the one below
      obtain ⟨O, hO, hxO, hOc, hOh, hOS, A, B, hOs, ⟨hA, hAO, hxA, hlA⟩, ⟨hB, hBO, hxB, hlB⟩⟩ :=
        hsides (p w) hw
      set Q := pathComponentIn (p ⁻¹' O) w
      have hwO : w ∈ p ⁻¹' O := hxO
      have hQo : IsOpen Q := (hO.preimage hpc.continuous).pathComponentIn w
      have hwQ : w ∈ Q := mem_pathComponentIn_self hwO
      have hone : ∀ a ∈ Q, ∀ b ∈ Q, p a = p b → a = b := fun a ⟨Γa, ha⟩ b ⟨Γb, hb⟩ h =>
        huniq Γb Γa h (hOh _ _ _ _ (fun t => ha t) fun t => hb t)
      have hup : ∀ {a : W}, a ∈ Q → ∀ {z : X} (η : Path (p a) z), (∀ t, η t ∈ O) →
          ∃ (b : W) (_ : p b = z) (Γ : Path a b), (∀ t, p (Γ t) = η t) ∧ ∀ t, Γ t ∈ Q := by
        intro a ha z η hη
        obtain ⟨b, hb, Γ, hΓ⟩ := hlift a η
        refine ⟨b, hb, Γ, hΓ, fun t => ?_⟩
        refine JoinedIn.trans ha ⟨initialSegment Γ t, fun s => ?_⟩
        obtain ⟨r, hr⟩ := initialSegment_mem Γ t s
        rw [mem_preimage, ← hr, hΓ]
        exact hη r
      -- a half below lifts to a half above
      have hhalf : ∀ (H : Set X) (c : V), IsPathConnected H → H ⊆ O \ S → p w ∈ closure H →
          (∀ z ∈ H, ∀ (hz : z ∈ Sᶜ) (η : Path (p w) z), (∀ t, η t ∈ O) →
            Lc.toFun z hz ((cl w).trans (.mk η)) = c) →
          IsPreconnected (Q ∩ p ⁻¹' H) ∧ Q ∩ p ⁻¹' H ⊆ (p ⁻¹' S)ᶜ ∧
            w ∈ closure (Q ∩ p ⁻¹' H) ∧ ∀ z ∈ Q ∩ p ⁻¹' H, lab z = c := by
        intro H c hH hHO hxH hlH
        refine ⟨?_, fun z hz => (hHO hz.2).2, ?_, fun z hz => ?_⟩
        · refine isPreconnected_of_forall_pair fun a ha b hb => ?_
          obtain ⟨η, hη⟩ := hH.joinedIn (p a) ha.2 (p b) hb.2
          obtain ⟨b', hb', Γ, hΓ, hΓQ⟩ := hup ha.1 η fun t => (hHO (hη t)).1
          obtain rfl : b' = b := hone b' (Γ.target ▸ hΓQ 1) b hb.1 hb'
          exact ⟨range Γ, range_subset_iff.2 fun t => ⟨hΓQ t, by
            rw [mem_preimage, hΓ]; exact hη t⟩, ⟨0, Γ.source⟩, ⟨1, Γ.target⟩,
            isPreconnected_range Γ.continuous⟩
        · rw [mem_closure_iff]
          intro N hN hwN
          obtain ⟨z, ⟨z', hz', rfl⟩, hzH⟩ := mem_closure_iff.1 hxH _
            (hpc.isLocalHomeomorph.isOpenMap _ (hN.inter hQo)) ⟨w, ⟨hwN, hwQ⟩, rfl⟩
          exact ⟨z', hz'.1, hz'.2, hzH⟩
        · obtain ⟨Γ, hΓ⟩ := hz.1
          rw [hlab (hHO hz.2).2, hcl Γ]
          exact hlH _ hz.2 _ (Γ.map hpc.continuous) hΓ
      refine ⟨Q, hQo.mem_nhds hwQ, Q ∩ p ⁻¹' A, Q ∩ p ⁻¹' B, hhalf A _ hA hAO hxA ?_,
        hhalf B _ hB hBO hxB ?_, fun z hz => ?_, fun z hz => ?_⟩
      · rw [hedge hw]
        exact fun z hz hzc η hη => hlA z hz hzc η hη _
      · rw [hedge hw]
        exact fun z hz hzc η hη => hlB z hz hzc η hη _
      · rcases hOs ((pathComponentIn_subset hz : z ∈ p ⁻¹' O) : p z ∈ O) with (h | h) | h
        · exact .inl (.inl h)
        · exact .inl (.inr ⟨hz, h⟩)
        · exact .inr ⟨hz, h⟩
      · obtain ⟨η, hη⟩ := hOS (p z) ⟨(pathComponentIn_subset hz.1 : z ∈ p ⁻¹' O), hz.2⟩
        obtain ⟨b, hb, Γ, hΓ, hΓQ⟩ := hup hwQ η fun t => (hη t).1
        obtain rfl : b = z := hone b (Γ.target ▸ hΓQ 1) z hz.1 hb
        rw [hedge hw, hedge (show p b ∈ S from hz.2), hcl Γ]
        exact Ls.map_path _ _ _ _ _ _ fun t => by
          show p (Γ t) ∈ S
          rw [hΓ]
          exact (hη t).2
    · refine (IsPathConnected.isConnected (F := {y ∈ p ⁻¹' S |
        s((edge y).1, (edge y).2) = s((edge w).1, (edge w).2)})
        ⟨w, ⟨hw, rfl⟩, fun {z} hz => ?_⟩).isPreconnected
      obtain ⟨hzS, hzE⟩ := hz
      rw [hedge hw, hedge hzS] at hzE
      obtain ⟨η, hηS, hcls⟩ := hfibre _ hw (cl w) _ hzS (cl z) hzE
      obtain ⟨z', hz', Γ, hΓ⟩ := hlift w η
      obtain rfl : z' = z := by
        refine hinj hz' ?_
        rw [hcl Γ, hcls, quotient_trans_cast_right]
        congr 1
        exact congrArg Homotopic.Quotient.mk (Path.ext (funext fun t => hΓ t))
      refine ⟨Γ, fun t => ?_⟩
      have ht : p (Γ t) ∈ S := by rw [hΓ]; exact hηS t
      refine ⟨ht, ?_⟩
      rw [hedge ht, hedge hw, hcl (initialSegment Γ t), Ls.map_path _ _ hw ht _ _ fun s => ?_]
      obtain ⟨r, hr⟩ := initialSegment_mem Γ t s
      show p (initialSegment Γ t s) ∈ S
      rw [← hr, hΓ]
      exact hηS r
  obtain ⟨a, rfl, rfl⟩ := hall q
  obtain ⟨b, rfl, rfl⟩ := hall q'
  simp only [Homotopic.Quotient.cast_rfl_rfl] at heq ⊢
  have he := R.component_eq hx hy (by rw [hlab hx, hlab hy, heq])
  rw [← preimage_compl] at he
  have hpath : IsPathConnected (connectedComponentIn (p ⁻¹' Sᶜ) a) :=
    hSc.connectedComponentIn.isConnected_iff_isPathConnected.1
      (isConnected_connectedComponentIn_iff.2 hx)
  obtain ⟨Γ, hΓ⟩ := hpath.joinedIn a (mem_connectedComponentIn hx) b
    (he.ge (mem_connectedComponentIn (show b ∈ p ⁻¹' Sᶜ from hy)))
  exact ⟨Γ.map hpc.continuous, fun t =>
    show Γ t ∈ p ⁻¹' Sᶜ from connectedComponentIn_subset _ _ (hΓ t), hcl Γ⟩

end Canon
