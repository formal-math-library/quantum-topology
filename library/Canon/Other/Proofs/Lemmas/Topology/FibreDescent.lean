import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Homotopy.Product
import Mathlib.Topology.UnitInterval

/-!
# Descent of functors on fundamental groupoids along open families of fibres

Let `Y` be an open subset of a product `X × P` all of whose fibres over `X` are non-empty and path
connected, and let a functor on the fundamental groupoid of `Y` send loops in fibres to identities.
Then every path of `X` has lifts to `Y` up to homotopy, and the functor agrees on paths of `Y` with
the same end points and homotopic projections. No local connectedness of `X` is needed: a lift of
one path of a homotopy lifts the neighbouring ones.

## Main results

* `Canon.FibreDescent.map_eq_of_homotopic`: paths with homotopic projections have equal images.
* `Canon.FibreDescent.exists_lift_homotopic`: paths lift up to homotopy.
-/

open CategoryTheory Topology Set Metric
open scoped unitInterval

noncomputable section

namespace Canon.FibreDescent

universe v u

variable {X P : Type*} [TopologicalSpace X] [TopologicalSpace P] {Y : Set (X × P)}

/-- Two paths of a product are homotopic if their components are. -/
theorem homotopic_prod {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] {a a' : A}
    {b b' : B} {p q : Path a a'} {p' q' : Path b b'} (h : p.Homotopic q) (h' : p'.Homotopic q') :
    (p.prod p').Homotopic (q.prod q') :=
  Nonempty.map2 Path.Homotopic.prodHomotopy h h'

section Groupoid

variable {Z : Type*} [TopologicalSpace Z] {C : Type u} [Category.{v} C]
  (G : FundamentalGroupoid Z ⥤ C) {a b c : Z}

/-- The image of a path under a functor on the fundamental groupoid. -/
def pathImage (δ : Path a b) : G.obj ⟨a⟩ ⟶ G.obj ⟨b⟩ :=
  G.map (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk δ))

theorem pathImage_congr {δ δ' : Path a b} (h : δ.Homotopic δ') :
    pathImage G δ = pathImage G δ' :=
  congrArg G.map ((FundamentalGroupoid.fromPath_eq_iff_homotopic δ δ').2 h)

theorem pathImage_trans (δ : Path a b) (δ' : Path b c) :
    pathImage G (δ.trans δ') = pathImage G δ ≫ pathImage G δ' :=
  G.map_comp (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk δ))
    (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk δ'))

theorem pathImage_refl : pathImage G (Path.refl a) = 𝟙 (G.obj ⟨a⟩) :=
  G.map_id _

theorem symm_comp_pathImage (δ : Path a b) :
    pathImage G δ.symm ≫ pathImage G δ = 𝟙 (G.obj ⟨b⟩) := by
  rw [← pathImage_trans, pathImage_congr G (Path.Homotopic.symm_trans δ), pathImage_refl]

/-- The image of the segment of a map of the line between two times. -/
def along (D : C(ℝ, Z)) (ω τ : ℝ) : G.obj ⟨D ω⟩ ⟶ G.obj ⟨D τ⟩ :=
  pathImage G ((PathConnectedSpace.somePath ω τ).map D.continuous)

theorem pathImage_map_eq_along (D : C(ℝ, Z)) {ω τ : ℝ} (l : Path ω τ) :
    pathImage G (l.map D.continuous) = along G D ω τ :=
  pathImage_congr G ((SimplyConnectedSpace.paths_homotopic l _).map D)

theorem along_self (D : C(ℝ, Z)) (ω : ℝ) : along G D ω ω = 𝟙 _ := by
  rw [← pathImage_map_eq_along G D (Path.refl ω)]
  exact (congrArg (pathImage G) (Path.ext rfl)).trans (pathImage_refl G)

theorem along_trans (D : C(ℝ, Z)) (ω τ υ : ℝ) :
    along G D ω τ ≫ along G D τ υ = along G D ω υ := by
  rw [along, along, ← pathImage_trans, ← Path.map_trans, pathImage_map_eq_along]

/-- For a map of a product, going along the second coordinate and then along the first agrees with
going along the first and then along the second. -/
theorem pathImage_square {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] (K : C(A × B, Z))
    {s s' : A} {t t' : B} (k : Path s s') (l : Path t t') :
    pathImage G (((Path.refl s).prod l).map K.continuous) ≫
        pathImage G ((k.prod (Path.refl t')).map K.continuous) =
      pathImage G ((k.prod (Path.refl t)).map K.continuous) ≫
        pathImage G (((Path.refl s').prod l).map K.continuous) := by
  rw [← pathImage_trans, ← pathImage_trans, ← Path.map_trans, ← Path.map_trans,
    Path.trans_prod_eq_prod_trans, Path.trans_prod_eq_prod_trans]
  refine pathImage_congr G ((homotopic_prod ?_ ?_).map K)
  · exact (Path.Homotopic.refl_trans k).trans (Path.Homotopic.trans_refl k).symm
  · exact (Path.Homotopic.trans_refl l).trans (Path.Homotopic.refl_trans l).symm

/-- Commutative squares compose. -/
theorem square_trans {x y z x' y' z' : C} {f : x ⟶ y} {g : y ⟶ z} {f' : x' ⟶ y'} {g' : y' ⟶ z'}
    {r : x ⟶ x'} {r' : y ⟶ y'} {r'' : z ⟶ z'} (h : f ≫ r' = r ≫ f') (h' : g ≫ r'' = r' ≫ g') :
    (f ≫ g) ≫ r'' = r ≫ f' ≫ g' := by
  rw [Category.assoc, h', ← Category.assoc, h, Category.assoc]

/-- A square is cancelled by one with an invertible side. -/
theorem square_cancel {x y z x' y' z' : C} {f : x ⟶ y} {g : y ⟶ z} {f' : x' ⟶ y'} {g' : y' ⟶ z'}
    {k : z' ⟶ y'} {r : x ⟶ x'} {r' : y ⟶ y'} {r'' : z ⟶ z'}
    (h : (f ≫ g) ≫ r'' = r ≫ f' ≫ g') (h' : g ≫ r'' = r' ≫ g') (hk : g' ≫ k = 𝟙 y') :
    f ≫ r' = r ≫ f' := by
  have := congrArg (· ≫ k) h
  simpa [Category.assoc, reassoc_of% h', hk] using this

/-- A commutative square between morphisms into and out of it. -/
theorem square_sandwich {a b x y x' y' : C} {f : x ⟶ y} {f' : x' ⟶ y'} {r : x ⟶ x'} {r' : y ⟶ y'}
    {l : a ⟶ x} {l' : a ⟶ x'} {k : y ⟶ b} {k' : y' ⟶ b} (h : f ≫ r' = r ≫ f') (hl : l ≫ r = l')
    (hk : r' ≫ k' = k) : l ≫ f ≫ k = l' ≫ f' ≫ k' := by
  rw [← hl, ← hk, Category.assoc, ← Category.assoc f, h, Category.assoc]

end Groupoid

/-- The hypothesis that the fibres are path connected. -/
def FibresConnected (Y : Set (X × P)) : Prop :=
  ∀ a b : Y, a.1.1 = b.1.1 → ∃ δ : Path a b, ∀ t, (δ t).1.1 = a.1.1

section Bridge

variable {C : Type u} [Category.{v} C] (G : FundamentalGroupoid Y ⥤ C)
  (hc : FibresConnected Y)

/-- The hypothesis that loops in fibres go to identities. -/
def KillsFibreLoops : Prop :=
  ∀ (a : Y) (δ : Path a a), (∀ t, (δ t).1.1 = a.1.1) → pathImage G δ = 𝟙 _

/-- The image of a chosen path in a fibre. -/
def bridge (a b : Y) (h : a.1.1 = b.1.1) : G.obj ⟨a⟩ ⟶ G.obj ⟨b⟩ :=
  pathImage G (hc a b h).choose

variable {G} (hG : KillsFibreLoops G)

include hG

theorem pathImage_eq_bridge {a b : Y} (δ : Path a b) (hδ : ∀ t, (δ t).1.1 = a.1.1) :
    pathImage G δ =
      bridge G hc a b ((hδ 1).symm.trans (by rw [δ.target])) := by
  have h : a.1.1 = b.1.1 := (hδ 1).symm.trans (by rw [δ.target])
  set ε := (hc a b h).choose
  have hε : ∀ t, (ε t).1.1 = a.1.1 := (hc a b h).choose_spec
  have h1 : pathImage G (δ.trans ε.symm) = 𝟙 _ := hG a _ fun t => by
    rw [Path.trans_apply]
    split
    exacts [hδ _, hε _]
  calc pathImage G δ = pathImage G δ ≫ pathImage G ε.symm ≫ pathImage G ε := by
        rw [symm_comp_pathImage, Category.comp_id]
    _ = bridge G hc a b h := by
        rw [← Category.assoc, ← pathImage_trans, h1, Category.id_comp]
        rfl

theorem bridge_self (a : Y) : bridge G hc a a rfl = 𝟙 _ :=
  hG a _ (hc a a rfl).choose_spec

theorem bridge_trans {a b c : Y} (h : a.1.1 = b.1.1) (h' : b.1.1 = c.1.1) :
    bridge G hc a b h ≫ bridge G hc b c h' = bridge G hc a c (h.trans h') := by
  rw [bridge, bridge, ← pathImage_trans]
  exact pathImage_eq_bridge hc hG _ fun t => by
    rw [Path.trans_apply]
    split
    exacts [(hc a b h).choose_spec _, ((hc b c h').choose_spec _).trans h.symm]

end Bridge

/-- A lift of a map of the line. -/
def lift (γ : C(ℝ, X)) (p : C(ℝ, P)) (hp : ∀ t, (γ t, p t) ∈ Y) : C(ℝ, Y) :=
  ⟨fun t => ⟨(γ t, p t), hp t⟩, by fun_prop⟩

variable (hY : IsOpen Y) (hc : FibresConnected Y) (hne : ∀ x, ∃ p, (x, p) ∈ Y)

include hY hc hne in
/-- A map of the line has a lift over the unit interval, extended by constants. -/
theorem exists_lift (γ : C(ℝ, X)) : ∃ p : C(ℝ, P), ∀ t ∈ Icc (0 : ℝ) 1, (γ t, p t) ∈ Y := by
  have hopen : ∀ c : P, IsOpen {t : I | (γ t, c) ∈ Y} := fun c => hY.preimage (by fun_prop)
  obtain ⟨t, ht0, htm, ⟨N, hN⟩, ht⟩ := exists_monotone_Icc_subset_open_cover_unitInterval hopen
    fun ω _ => mem_iUnion.2 (hne (γ ω))
  suffices ∀ k, ∃ p : C(ℝ, P), ∀ ω ∈ Icc (0 : ℝ) (t k : ℝ), (γ ω, p ω) ∈ Y by
    obtain ⟨p, hp⟩ := this N
    exact ⟨p, fun ω hω => hp ω ⟨hω.1, hω.2.trans (by rw [hN N le_rfl]; simp)⟩⟩
  intro k
  induction k with
  | zero =>
    obtain ⟨c, hc'⟩ := hne (γ 0)
    refine ⟨ContinuousMap.const ℝ c, fun ω hω => ?_⟩
    obtain rfl : ω = 0 := le_antisymm (hω.2.trans_eq (by simp [ht0])) hω.1
    exact hc'
  | succ k ih =>
    obtain ⟨p, hp⟩ := ih
    obtain ⟨c, hcs⟩ := ht k
    have hle : t k ≤ t (k + 1) := htm (Nat.le_succ k)
    obtain ⟨δ, hδ⟩ := hc ⟨(γ (t k), p (t k)), hp _ ⟨(t k).2.1, le_rfl⟩⟩
      ⟨(γ (t k), c), hcs ⟨le_rfl, hle⟩⟩ rfl
    let π : Path (p (t k)) c := δ.map (f := fun y : Y => y.1.2) (by fun_prop)
    obtain ⟨u, v, hu, -, hku, hπv, huv⟩ := generalized_tube_lemma
      (isCompact_singleton (x := (t k : ℝ))) (isCompact_range π.continuous)
      (hY.preimage (f := fun z : ℝ × P => (γ z.1, z.2)) (by fun_prop)) (by
        rintro ⟨ω, z⟩ ⟨rfl, s, rfl⟩
        show (γ (t k), (δ s).1.2) ∈ Y
        have := (δ s).2
        rwa [show (δ s).1 = (γ (t k), (δ s).1.2) from Prod.ext (hδ s) rfl] at this)
    obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.1 hu (t k : ℝ) (hku rfl)
    refine ⟨⟨fun ω => if ω ≤ (t k : ℝ) then p ω else π.extend ((ω - t k) / (η / 2)), ?_⟩,
      fun ω hω => ?_⟩
    · exact Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const
        fun ω hω => by simp [show ω = (t k : ℝ) from hω]
    · show (γ ω, if ω ≤ (t k : ℝ) then p ω else π.extend ((ω - t k) / (η / 2))) ∈ Y
      split_ifs with h
      · exact hp ω ⟨hω.1, h⟩
      · push Not at h
        rcases le_or_gt ω ((t k : ℝ) + η / 2) with h' | h'
        · have hmem : π.extend ((ω - t k) / (η / 2)) ∈ range π := by
            rw [← Path.extend_range]; exact mem_range_self _
          exact huv (a := (ω, π.extend ((ω - t k) / (η / 2))))
            ⟨hball (by rw [mem_ball, Real.dist_eq, abs_of_pos (sub_pos.2 h)]; linarith),
              hπv hmem⟩
        · rw [Path.extend_of_one_le _ (by rw [le_div_iff₀ (by linarith)]; linarith)]
          exact hcs (a := ⟨ω, hω.1, hω.2.trans (t (k + 1)).2.2⟩) ⟨h.le, hω.2⟩

variable {C : Type u} [Category.{v} C] {G : FundamentalGroupoid Y ⥤ C} (hG : KillsFibreLoops G)

include hY hG in
/-- Two lifts of a map of the line are intertwined by the paths in fibres between them. -/
theorem along_comp_bridge (γ : C(ℝ, X)) (p q : C(ℝ, P)) (hp : ∀ t, (γ t, p t) ∈ Y)
    (hq : ∀ t, (γ t, q t) ∈ Y) (ω τ : ℝ) :
    along G (lift γ p hp) ω τ ≫ bridge G hc (lift γ p hp τ) (lift γ q hq τ) rfl =
      bridge G hc (lift γ p hp ω) (lift γ q hq ω) rfl ≫ along G (lift γ q hq) ω τ := by
  let Q : Set ℝ :=
    {τ | along G (lift γ p hp) ω τ ≫ bridge G hc (lift γ p hp τ) (lift γ q hq τ) rfl =
      bridge G hc (lift γ p hp ω) (lift γ q hq ω) rfl ≫ along G (lift γ q hq) ω τ}
  have local_square : ∀ τ₀, ∀ᶠ τ in 𝓝 τ₀,
      along G (lift γ p hp) τ₀ τ ≫ bridge G hc (lift γ p hp τ) (lift γ q hq τ) rfl =
        bridge G hc (lift γ p hp τ₀) (lift γ q hq τ₀) rfl ≫ along G (lift γ q hq) τ₀ τ := by
    intro τ₀
    obtain ⟨δ, hδ⟩ := hc (lift γ p hp τ₀) (lift γ q hq τ₀) rfl
    let π : Path (p τ₀) (q τ₀) := δ.map (f := fun y : Y => y.1.2) (by fun_prop)
    obtain ⟨u, v, hu, hv, hτu, hπv, huv⟩ := generalized_tube_lemma
      (isCompact_singleton (x := τ₀)) (isCompact_range π.continuous)
      (hY.preimage (f := fun z : ℝ × P => (γ z.1, z.2)) (by fun_prop)) (by
        rintro ⟨υ, z⟩ ⟨hυ, s, rfl⟩
        obtain rfl : υ = τ₀ := hυ
        show (γ υ, (δ s).1.2) ∈ Y
        have := (δ s).2
        rwa [show (δ s).1 = (γ υ, (δ s).1.2) from Prod.ext (hδ s) rfl] at this)
    have hnh : u ∩ (p ⁻¹' v ∩ q ⁻¹' v) ∈ 𝓝 τ₀ := Filter.inter_mem (hu.mem_nhds (hτu rfl))
      (Filter.inter_mem (p.continuousAt τ₀ (hv.mem_nhds (hπv ⟨0, π.source⟩)))
        (q.continuousAt τ₀ (hv.mem_nhds (hπv ⟨1, π.target⟩))))
    obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.1 hnh
    filter_upwards [ball_mem_nhds τ₀ hη] with τ hτ
    let U : Set ℝ := ball τ₀ η
    have : ContractibleSpace U := (convex_ball τ₀ η).contractibleSpace ⟨τ₀, mem_ball_self hη⟩
    let i₀ : U := ⟨τ₀, mem_ball_self hη⟩
    let i : U := ⟨τ, hτ⟩
    let a : C(U, v) := ⟨fun ω => ⟨p ω, (hball ω.2).2.1⟩, by fun_prop⟩
    let b : C(U, v) := ⟨fun ω => ⟨q ω, (hball ω.2).2.2⟩, by fun_prop⟩
    let Ψ : C(U × v, Y) := ⟨fun z => ⟨(γ z.1, z.2),
      huv (a := ((z.1 : ℝ), (z.2 : P))) ⟨(hball z.1.2).1, z.2.2⟩⟩, by fun_prop⟩
    let l : Path i₀ i := PathConnectedSpace.somePath i₀ i
    let w : Path (a i₀) (b i₀) :=
      { toFun := fun s => ⟨π s, hπv (mem_range_self s)⟩
        continuous_toFun := by fun_prop
        source' := Subtype.ext π.source
        target' := Subtype.ext π.target }
    let la := l.map a.continuous
    let lb := l.map b.continuous
    have key : ((l.prod la).trans ((Path.refl i).prod ((la.symm.trans w).trans lb))).Homotopic
        (((Path.refl i₀).prod w).trans (l.prod lb)) := by
      rw [Path.trans_prod_eq_prod_trans, Path.trans_prod_eq_prod_trans]
      refine homotopic_prod (SimplyConnectedSpace.paths_homotopic _ _) ?_
      rw [← Path.Homotopic.Quotient.eq]
      simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
      rw [← Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc,
        Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]
    have h := pathImage_congr G (key.map Ψ)
    rw [Path.map_trans, Path.map_trans, pathImage_trans, pathImage_trans,
      pathImage_eq_bridge hc hG (((Path.refl i).prod ((la.symm.trans w).trans lb)).map
        Ψ.continuous) (fun _ => rfl),
      pathImage_eq_bridge hc hG (((Path.refl i₀).prod w).map Ψ.continuous) (fun _ => rfl)] at h
    have ep : pathImage G ((l.prod la).map Ψ.continuous) = along G (lift γ p hp) τ₀ τ :=
      pathImage_map_eq_along G (lift γ p hp) (l.map continuous_subtype_val)
    have eq' : pathImage G ((l.prod lb).map Ψ.continuous) = along G (lift γ q hq) τ₀ τ :=
      pathImage_map_eq_along G (lift γ q hq) (l.map continuous_subtype_val)
    exact (congrArg (· ≫ _) ep.symm).trans (h.trans (congrArg (_ ≫ ·) eq'))
  have step : ∀ τ₀, ∀ᶠ τ in 𝓝 τ₀, (τ ∈ Q ↔ τ₀ ∈ Q) := fun τ₀ => by
    filter_upwards [local_square τ₀] with τ hτ
    have hp' := along_trans G (lift γ p hp) ω τ₀ τ
    have hq' := along_trans G (lift γ q hq) ω τ₀ τ
    constructor
    · intro h
      exact square_cancel ((congrArg (· ≫ _) hp').trans (h.trans (congrArg (_ ≫ ·) hq'.symm))) hτ
        ((along_trans G (lift γ q hq) τ₀ τ τ₀).trans (along_self G _ _))
    · intro h
      exact (congrArg (· ≫ _) hp'.symm).trans
        ((square_trans h hτ).trans (congrArg (_ ≫ ·) hq'))
  have hclop : IsClopen Q := by
    constructor
    · exact isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun τ₀ h => by
        filter_upwards [step τ₀] with τ hτ hQ using h (hτ.1 hQ))
    · exact isOpen_iff_mem_nhds.2 fun τ₀ h => by
        filter_upwards [step τ₀] with τ hτ using hτ.2 h
  have hω : ω ∈ Q := by simp [Q, along_self]
  exact (hclop.eq_univ ⟨ω, hω⟩).ge (mem_univ τ)

include hY hc hne hG in
/-- Paths with the same end points and homotopic projections have the same image. -/
theorem map_eq_of_homotopic {a b : Y} (δ₀ δ₁ : Path a b)
    (h : (δ₀.map (f := fun y : Y => y.1.1) (by fun_prop)).Homotopic
      (δ₁.map (f := fun y : Y => y.1.1) (by fun_prop))) :
    pathImage G δ₀ = pathImage G δ₁ := by
  obtain ⟨F⟩ := h
  let pr : C(ℝ, I) := ⟨projIcc 0 1 zero_le_one, continuous_projIcc⟩
  let H : C(ℝ × ℝ, X) := ⟨fun z => F (pr z.1, pr z.2), by fun_prop⟩
  let γ : ℝ → C(ℝ, X) := fun s => ⟨fun t => H (s, t), by fun_prop⟩
  have pr0 : pr 0 = 0 := projIcc_left zero_le_one
  have pr1 : pr 1 = 1 := projIcc_right zero_le_one
  have pr_pr : ∀ t, pr (pr t : ℝ) = pr t := fun t => projIcc_val zero_le_one (pr t)
  have h0 : ∀ s, γ s 0 = a.1.1 := fun s =>
    (congrArg (fun t => F (pr s, t)) pr0).trans (F.source _)
  have h1 : ∀ s, γ s 1 = b.1.1 := fun s =>
    (congrArg (fun t => F (pr s, t)) pr1).trans (F.target _)
  let V : ∀ (s : ℝ) (p : C(ℝ, P)), (∀ t, (γ s t, p t) ∈ Y) → (G.obj ⟨a⟩ ⟶ G.obj ⟨b⟩) :=
    fun s p hp => bridge G hc a (lift (γ s) p hp 0) (h0 s).symm ≫
      along G (lift (γ s) p hp) 0 1 ≫ bridge G hc (lift (γ s) p hp 1) b (h1 s)
  have hV : ∀ s p q hp hq, V s p hp = V s q hq := fun s p q hp hq => by
    exact square_sandwich (along_comp_bridge hY hc hG (γ s) p q hp hq 0 1)
      (bridge_trans hc hG _ _) (bridge_trans hc hG _ _)
  have hlift : ∀ s, ∃ p : C(ℝ, P), ∀ t, (γ s t, p t) ∈ Y := fun s => by
    obtain ⟨p, hp⟩ := exists_lift hY hc hne (γ s)
    refine ⟨p.comp ⟨fun t => (pr t : ℝ), by fun_prop⟩, fun t => ?_⟩
    have e : γ s t = γ s (pr t : ℝ) := congrArg (fun r => F (pr s, r)) (pr_pr t).symm
    rw [e]
    exact hp _ (pr t).2
  choose p hp using hlift
  have hconst : ∀ s₀, ∀ᶠ s in 𝓝 s₀, V s (p s) (hp s) = V s₀ (p s₀) (hp s₀) := by
    intro s₀
    let p₀ : C(ℝ, P) := (p s₀).comp ⟨fun t => (pr t : ℝ), by fun_prop⟩
    have e : ∀ s t, γ s t = γ s (pr t : ℝ) := fun s t =>
      congrArg (fun r => F (pr s, r)) (pr_pr t).symm
    have hp₀ : ∀ t, (γ s₀ t, p₀ t) ∈ Y := fun t => by
      rw [e s₀ t]
      exact hp s₀ _
    obtain ⟨u, v, hu, -, hsu, hIv, huv⟩ := generalized_tube_lemma
      (isCompact_singleton (x := s₀)) (isCompact_Icc (a := (0 : ℝ)) (b := 1))
      (hY.preimage (f := fun z : ℝ × ℝ => (H z, p₀ z.2)) (by fun_prop)) (by
        rintro ⟨s, t⟩ ⟨rfl, -⟩
        exact hp₀ t)
    obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.1 hu s₀ (hsu rfl)
    filter_upwards [ball_mem_nhds s₀ hη] with s hs
    have hval : ∀ s' ∈ ball s₀ η, ∀ t, (γ s' t, p₀ t) ∈ Y := fun s' hs' t => by
      have h' := huv (a := (s', (pr t : ℝ))) ⟨hball hs', hIv (pr t).2⟩
      show (γ s' t, (p s₀) (pr t : ℝ)) ∈ Y
      rw [e s' t]
      simpa [p₀, γ, pr_pr] using h'
    have : ContractibleSpace (ball s₀ η) :=
      (convex_ball s₀ η).contractibleSpace ⟨s₀, mem_ball_self hη⟩
    let K : C(ball s₀ η × ℝ, Y) :=
      ⟨fun z => ⟨(γ z.1 z.2, p₀ z.2), hval _ z.1.2 _⟩,
        (Continuous.prodMk (show Continuous fun z : ball s₀ η × ℝ => H (z.1, z.2) by fun_prop)
          (by fun_prop)).subtype_mk _⟩
    let k : Path (⟨s₀, mem_ball_self hη⟩ : ball s₀ η) ⟨s, hs⟩ :=
      PathConnectedSpace.somePath _ _
    let l : Path (0 : ℝ) 1 := PathConnectedSpace.somePath _ _
    have hsq := pathImage_square G K k l
    rw [pathImage_eq_bridge hc hG ((k.prod (Path.refl 1)).map K.continuous) (fun r =>
        (h1 (k r : ℝ)).trans (h1 s₀).symm),
      pathImage_eq_bridge hc hG ((k.prod (Path.refl 0)).map K.continuous) (fun r =>
        (h0 (k r : ℝ)).trans (h0 s₀).symm)] at hsq
    have e₀ : pathImage G (((Path.refl (⟨s₀, mem_ball_self hη⟩ : ball s₀ η)).prod l).map
        K.continuous) = along G (lift (γ s₀) p₀ hp₀) 0 1 :=
      pathImage_map_eq_along G (lift (γ s₀) p₀ hp₀) l
    have e₁ : pathImage G (((Path.refl (⟨s, hs⟩ : ball s₀ η)).prod l).map K.continuous) =
        along G (lift (γ s) p₀ (hval s hs)) 0 1 :=
      pathImage_map_eq_along G (lift (γ s) p₀ (hval s hs)) l
    rw [hV s (p s) p₀ (hp s) (hval s hs), hV s₀ (p s₀) p₀ (hp s₀) hp₀]
    exact (square_sandwich ((congrArg (· ≫ _) e₀.symm).trans (hsq.trans (congrArg (_ ≫ ·) e₁)))
      (bridge_trans hc hG _ _) (bridge_trans hc hG _ _)).symm
  have hloc : IsLocallyConstant fun s => V s (p s) (hp s) :=
    (IsLocallyConstant.iff_eventually_eq _).2 hconst
  have ends : ∀ (s : ℝ) (δ : Path a b), (∀ t, γ s t = (δ (pr t)).1.1) →
      pathImage G δ = V s (p s) (hp s) := by
    intro s δ hδ
    let q : C(ℝ, P) := ⟨fun t => (δ (pr t)).1.2, by fun_prop⟩
    have hq : ∀ t, (γ s t, q t) ∈ Y := fun t => by
      rw [hδ t]
      exact (δ (pr t)).2
    rw [hV s (p s) q (hp s) hq]
    have key : ∀ (D : C(ℝ, Y)) (a' b' : Y) (δ' : Path a' b') (ha : a'.1.1 = (D 0).1.1)
        (hb : (D 1).1.1 = b'.1.1), (∀ t, δ' t = D t) →
        pathImage G δ' = bridge G hc a' (D 0) ha ≫ along G D 0 1 ≫ bridge G hc (D 1) b' hb := by
      intro D a' b' δ' ha hb hD
      obtain rfl : a' = D 0 := δ'.source.symm.trans (by simpa using hD 0)
      obtain rfl : b' = D 1 := δ'.target.symm.trans (by simpa using hD 1)
      rw [bridge_self hc hG, bridge_self hc hG, Category.id_comp, Category.comp_id]
      have el : δ' = Path.map (⟨⟨fun t : I => (t : ℝ), continuous_subtype_val⟩, rfl, rfl⟩ :
          Path (0 : ℝ) 1) D.continuous := Path.ext (funext hD)
      exact (congrArg (pathImage G) el).trans (pathImage_map_eq_along G D _)
    exact key (lift (γ s) q hq) a b δ (h0 s).symm (h1 s) fun t =>
      Subtype.ext (Prod.ext ((congrArg (fun r => (δ r).1.1) (projIcc_val zero_le_one t).symm).trans
        (hδ t).symm) (congrArg (fun r => (δ r).1.2) (projIcc_val zero_le_one t).symm))
  rw [ends 0 δ₀ fun t => (congrArg (fun r => F (r, pr t)) pr0).trans (F.apply_zero (pr t)),
    ends 1 δ₁ fun t => (congrArg (fun r => F (r, pr t)) pr1).trans (F.apply_one (pr t))]
  exact hloc.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ 0) (mem_univ 1)

include hY hc hne in
/-- Every path between projections lifts up to homotopy. -/
theorem exists_lift_homotopic {a b : Y} (γ₀ : Path a.1.1 b.1.1) :
    ∃ δ : Path a b, (δ.map (f := fun y : Y => y.1.1) (by fun_prop)).Homotopic γ₀ := by
  obtain ⟨p, hp⟩ := exists_lift hY hc hne ⟨γ₀.extend, γ₀.continuous_extend⟩
  have hp' : ∀ t : I, (γ₀ t, p t) ∈ Y := fun t => by simpa using hp t t.2
  let a' : Y := ⟨(a.1.1, p 0), by simpa using hp' 0⟩
  let b' : Y := ⟨(b.1.1, p 1), by simpa using hp' 1⟩
  obtain ⟨α, hα⟩ := hc a a' rfl
  obtain ⟨β, hβ⟩ := hc b' b rfl
  let m : Path a' b' :=
    { toFun := fun t => ⟨(γ₀ t, p t), hp' t⟩
      continuous_toFun := by fun_prop
      source' := Subtype.ext (Prod.ext γ₀.source rfl)
      target' := Subtype.ext (Prod.ext γ₀.target rfl) }
  refine ⟨(α.trans m).trans β, ?_⟩
  have eα : α.map (f := fun y : Y => y.1.1) (by fun_prop) = Path.refl a.1.1 :=
    Path.ext (funext hα)
  have eβ : β.map (f := fun y : Y => y.1.1) (by fun_prop) = Path.refl b.1.1 :=
    Path.ext (funext hβ)
  have em : m.map (f := fun y : Y => y.1.1) (by fun_prop) = γ₀ := Path.ext rfl
  rw [Path.map_trans, Path.map_trans, eα, eβ, em]
  exact (Path.Homotopic.trans_refl _).trans (Path.Homotopic.refl_trans _)

end Canon.FibreDescent

end
