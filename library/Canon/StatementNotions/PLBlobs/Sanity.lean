import Canon.Lemmas.StatementNotions.BallRefinement.Families
import Canon.Lemmas.StatementNotions.PLBlobs.Cuts
import Canon.Lemmas.StatementNotions.PLBlobs.Parts
import Canon.Lemmas.StatementNotions.PLBlobs.Polytopes
import Canon.StatementNotions.PLBlobs
import Canon.StatementNotions.PLFields.Sanity

/-!
# Tests for blobs

* A ball is a blob in itself, an interval with its ends glued is a blob in the boundary of a square,
  and the polytopes of full dimension in a polytope are blobs, ordered by inclusion.
* Interior points of a blob are identified with no other point.  An embedded blob is determined by
  its image, but a circle is the image of two blobs of which neither lies inside the other.  There
  are no blobs in the empty manifold, and a constant map is no part.
* Two blobs of a configuration are nested or have disjoint interiors.  So overlapping blobs form no
  configuration.  The balls of a gluing decomposition form one, for instance the halves of a cube,
  and so do two of its quarters that meet in codimension two.
* The two operations of the source: on a ball, the ball itself can be added to every configuration,
  and configurations are glued.
* Maps to a space split along every blob, and their restrictions and replacements are the expected
  ones.  Labelled points do not split along a blob with a point on its boundary.
-/

noncomputable section

namespace PLBlob.PLBlobsSanity

open Set Function PLTopology PLManifoldSanity PLFieldsSanity

variable {k n : ℕ} {X : Manifold (k + 1)}

/-! ### Blobs -/

/-- A ball is a blob in itself. -/
theorem exists_bijective_map (hX : X.IsBall) : ∃ b : Blob X, Bijective b.map := by
  obtain ⟨b, e, h⟩ := Blob.exists_of_isPart hX (isPart_id X)
  exact ⟨b, h ▸ EquivLike.bijective e⟩

/-- **Parts of the boundary of a blob may be glued**: the boundary of a square is an interval with
its ends glued. -/
theorem exists_not_injective_map :
    ∃ b : Blob (cubeManifold 2).boundary, Surjective b.map ∧ ¬Injective b.map := by
  have h := (isDecomposition_homeo Unit (.refl (cubeManifold 1).carrier)).isGluingMap_comp
    (isGluingMap_proj closeUp)
  obtain ⟨b, e, hb⟩ := Blob.exists_of_isPart (isBall_cubeManifold 1) (h.isPart ())
  refine ⟨b, hb ▸ closeUp.proj_surjective.comp (EquivLike.surjective e), fun hinj => ?_⟩
  refine not_injective_proj closeUp (h := ⟨⟨0, le_rfl, fun _ => zero_le_one⟩⟩) fun x y hxy => ?_
  refine EquivLike.injective e.symm (hinj ?_)
  rw [← hb]
  simpa using hxy

/-- Interior points of a part are identified with no other point. -/
theorem eq_of_apply_eq {D : Manifold (k + 1)} {p : D → X} (hp : IsPart p) {x y : D}
    (hx : x ∉ range D.incl) (h : p x = p y) : x = y := by
  obtain ⟨M, s, hp⟩ := hp
  obtain ⟨c⟩ := exists_coarsening hp
  refine c.isSum.injective_left (c.rest.eq_of_proj_eq (fun h' => hx (c.isSum.mem_rim h')) ?_)
  rw [c.rest_i, c.rest_i, h]

/-- A constant map is no part. -/
theorem not_isPart_const (p : X) : ¬IsPart (fun _ => p : cubeManifold (k + 1) → X) := fun h => by
  let x : cube (k + 1) := ⟨fun _ => 1 / 2, fun _ => by norm_num, fun _ => by norm_num⟩
  have hx := eq_of_apply_eq (x := x) (y := ⟨0, le_rfl, zero_le_one⟩) h
    (fun hx => by simpa [x] using (range_incl_cubeManifold x).1 hx) rfl
  have := congrFun (congrArg Subtype.val hx) 0
  norm_num [x] at this

/-- An embedded blob is determined by its image. -/
theorem eq_of_range_eq {a b : Blob X} (ha : Injective a.map) (hb : Injective b.map)
    (h : range a.map = range b.map) : a = b := by
  obtain ⟨t, ht, htb⟩ := exists_lift b.isPart_map.isPL hb a.isPart_map.isPL
    fun x => h.subset (mem_range_self x)
  obtain ⟨e, rfl⟩ := exists_homeo_of_bijective ht ⟨fun x y hxy => ha (by rw [← htb, hxy, htb]),
    fun y => (h.superset (mem_range_self y)).imp fun x hx => hb ((htb x).trans hx)⟩
  exact Quotient.out_equiv_out.1 ⟨e, funext htb⟩

/-- **A blob is more than its image**: the boundary of a square is an interval with its ends glued
at a corner, and also one with its ends glued at the opposite corner.  These two blobs have the same
image, but neither lies inside the other. -/
theorem exists_range_eq_not_le : ∃ a b : Blob (cubeManifold 2).boundary,
    range a.map = range b.map ∧ ¬a ≤ b ∧ ¬b ≤ a := by
  let c : (Fin 2 → ℝ) →ᵃ[ℝ] (Fin 2 → ℝ) := AffineMap.const ℝ _ 1 - AffineMap.id ℝ _
  have hc : Continuous c := c.continuous_of_finiteDimensional
  have hC (x) (hx : x ∈ cube 2) : c x ∈ cube 2 :=
    ⟨fun i => sub_nonneg.2 (hx.2 i), fun i => sub_le_self _ (hx.1 i)⟩
  let r : (cubeManifold 2).Homeo (cubeManifold 2) :=
    .ofAffine c c hc hc hC hC (fun x _ => sub_sub_cancel _ x) fun x _ => sub_sub_cancel _ x
  let γ (s : ℝ) : cube 1 := ⟨fun _ => projIcc 0 1 zero_le_one s,
    fun _ => (projIcc 0 1 zero_le_one s).2.1, fun _ => (projIcc 0 1 zero_le_one s).2.2⟩
  have hγ : Continuous γ := by fun_prop
  have hγs {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : (γ s).1 0 = s := by simp [γ, projIcc_of_mem _ hs]
  have hend {x : cube 1} (hx : x ∈ range (cubeManifold 1).incl) : x = γ 0 ∨ x = γ 1 := by
    obtain ⟨i, hi⟩ := (range_incl_cubeManifold x).1 hx
    obtain rfl := Subsingleton.elim (α := Fin 1) i 0
    exact hi.imp (fun h => Subtype.ext (funext (Fin.forall_fin_one.2 (by simp [γ, h]))))
      fun h => Subtype.ext (funext (Fin.forall_fin_one.2 (by simp [γ, h])))
  have key {f g : cubeManifold 1 → (cubeManifold 2).boundary} (hg : IsPart g)
      (hf : f (γ 0) = f (γ 1)) (h0 : g (γ 0) ≠ f (γ 0)) (h1 : g (γ 1) ≠ f (γ 0))
      {t : cubeManifold 1 → cubeManifold 1} (ht : IsPart t) : g ∘ t ≠ f := by
    intro h
    have ht0 : t (γ 0) = t (γ 1) := by
      refine eq_of_apply_eq hg (fun hx => ?_) ((congrFun h _).trans (hf.trans (congrFun h _).symm))
      obtain hx | hx := hend hx
      · exact h0 ((congrArg g hx.symm).trans (congrFun h _))
      · exact h1 ((congrArg g hx.symm).trans (congrFun h _))
    let φ (s : ℝ) : ℝ := (t (γ s)).1 0
    have hφ : Continuous φ :=
      (continuous_apply 0).comp (continuous_subtype_val.comp (ht.isPL.continuous.comp hγ))
    have inj {s u : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1) (hsu : φ s = φ u) :
        s = u := by
      have hx : γ s ∉ range (cubeManifold 1).incl := fun hx => by
        obtain ⟨i, hi⟩ := (range_incl_cubeManifold _).1 hx
        obtain rfl := Subsingleton.elim (α := Fin 1) i 0
        rw [hγs (Ioo_subset_Icc_self hs)] at hi
        exact hi.elim hs.1.ne' hs.2.ne
      have := eq_of_apply_eq ht hx (Subtype.ext (funext (Fin.forall_fin_one.2 hsu)))
      rw [← hγs (Ioo_subset_Icc_self hs), this, hγs hu]
    have h2 : φ (1 / 2) ≠ φ 0 := fun h => by
      have := inj (by norm_num) (by norm_num) h
      norm_num at this
    have h01 : φ 0 = φ 1 := congrArg (fun x : cube 1 => x.1 0) ht0
    have hm {a b : ℝ} : (a + b) / 2 ∈ uIcc a b := by
      rcases le_total a b with h | h <;> simp only [h, uIcc_of_le, uIcc_of_ge] <;>
        constructor <;> linarith
    obtain ⟨s, hs, hsm⟩ := intermediate_value_uIcc (a := 0) (b := 1 / 2) hφ.continuousOn hm
    obtain ⟨u, hu, hum⟩ := intermediate_value_uIcc (a := 1) (b := 1 / 2) hφ.continuousOn hm
    rw [uIcc_of_le (by norm_num)] at hs
    rw [uIcc_of_ge (by norm_num)] at hu
    rw [← h01, ← hsm] at hum
    have hs0 : s ≠ 0 := fun h => h2 (by rw [h] at hsm; linarith)
    have hs2 : s ≠ 1 / 2 := fun h => h2 (by rw [h] at hsm; linarith)
    have := inj ⟨hs.1.lt_of_ne' hs0, by linarith [hs.2]⟩ ⟨by linarith [hu.1], hu.2⟩ hum.symm
    exact hs2 (le_antisymm hs.2 (this ▸ hu.1))
  have hp : IsPart closeUp.proj :=
    ((isDecomposition_homeo Unit (.refl (cubeManifold 1).carrier)).isGluingMap_comp
      (isGluingMap_proj closeUp)).isPart ()
  have hq : IsPart (r.boundary ∘ closeUp.proj) := (isPart_homeo r.boundary).comp hp
  obtain ⟨a, ea, ha⟩ := Blob.exists_of_isPart (isBall_cubeManifold 1) hp
  obtain ⟨b, eb, hb⟩ := Blob.exists_of_isPart (isBall_cubeManifold 1) hq
  have h01 : closeUp.proj (γ 0) = closeUp.proj (γ 1) :=
    (closeUp.proj_eq_iff _ _).2 (.inr ⟨⟨0, le_rfl, fun _ => zero_le_one⟩, .inl
      ⟨Subtype.ext (funext (Fin.forall_fin_one.2 (hγs (s := 0) (by simp)))),
        Subtype.ext (funext (Fin.forall_fin_one.2 (hγs (s := 1) (by simp))))⟩⟩)
  have hr : r.boundary (closeUp.proj (γ 0)) ≠ closeUp.proj (γ 0) := fun h => by
    have h1 : (1 : ℝ) - pathFst ((γ 0).1 0) = pathFst ((γ 0).1 0) :=
      congrFun (congrArg Subtype.val h) (0 : Fin 2)
    rw [hγs (by simp)] at h1
    norm_num [pathFst] at h1
  refine ⟨a, b, ?_, fun ⟨t, ht, h⟩ => ?_, fun ⟨t, ht, h⟩ => ?_⟩
  · rw [← ha, ← hb, (closeUp.proj_surjective.comp (EquivLike.surjective ea)).range_eq,
      (((EquivLike.surjective r.boundary).comp closeUp.proj_surjective).comp
        (EquivLike.surjective eb)).range_eq]
  · exact key hq h01 hr (h01 ▸ hr) (((isPart_homeo eb).comp ht).comp (isPart_homeo ea.symm))
      (funext fun x => (congrFun hb _).trans ((congrFun h _).trans ((congrFun ha _).symm.trans
        (congrArg closeUp.proj (ea.apply_symm_apply x)))))
  · exact key hp (congrArg r.boundary h01) hr.symm (h01 ▸ hr.symm)
      (((isPart_homeo ea).comp ht).comp (isPart_homeo eb.symm))
      (funext fun x => (congrFun ha _).trans ((congrFun h _).trans ((congrFun hb _).symm.trans
        (congrArg (r.boundary ∘ closeUp.proj) (eb.apply_symm_apply x)))))

/-- There are no blobs in the empty manifold. -/
theorem isEmpty_blob [hX : IsEmpty X] : IsEmpty (Blob X) :=
  ⟨fun b => hX.false (b.map b.exists_notMem_rim.choose)⟩

/-! ### Configurations -/

section IsCut

variable {S : SystemOfFields n} {Q : Finset (Blob X)} {x : S.Field X} {a b : Blob X}

/-- **Two blobs of a configuration** are nested or have disjoint interiors. -/
theorem le_or_le_or_disjoint (hx : S.IsCut Q x) (ha : a ∈ Q) (hb : b ∈ Q) :
    a ≤ b ∨ b ≤ a ∨ Disjoint (interior (range a.map)) (interior (range b.map)) := by
  obtain ⟨M, h, m, -, hQ⟩ := hx
  obtain ⟨c₁⟩ := exists_coarsening (hQ a ha)
  obtain ⟨d, hd, hdb⟩ | hb' := c₁.parts b.map (hQ b hb)
  · exact .inr (.inl ⟨d, ⟨_, _, hd⟩, hdb⟩)
  obtain ⟨c₂⟩ := exists_coarsening hb'
  obtain ⟨R, d, d', hd, hdi⟩ | hr := c₂.exists_lift_or_subset c₁.isSum
  · exact .inl (c₂.le_of_comp_eq c₁.rest_comp_i hd hdi)
  · rw [c₁.rest_comp_i, closure_compl, subset_compl_iff_disjoint_left] at hr
    exact .inr (.inr (hr.mono_right interior_subset))

/-- Every field splits along the empty configuration. -/
theorem isCut_empty (x : S.Field X) : S.IsCut ∅ x :=
  ⟨X, .homeo (.refl _), x, S.restricts_id x, by simp⟩

/-- Blobs of a configuration can be forgotten. -/
theorem isCut_mono {P : Finset (Blob X)} (hx : S.IsCut Q x) (h : P ⊆ Q) : S.IsCut P x :=
  hx.mono h

/-- A homeomorphism is a part of every gluing decomposition. -/
theorem hasPart_of_bijective {k : ℕ} {D M W : Manifold k} (h : GluingSequence M W) {p : D → W}
    (hp : IsPL p) (hb : Bijective p) : h.HasPart p := by
  induction h with
  | homeo e =>
    obtain ⟨R, j, hj⟩ := Manifold.exists_isSum (e.symm.isPL.comp hp)
      ((EquivLike.injective e.symm).comp hb.1)
      (by rw [((EquivLike.surjective e.symm).comp hb.2).range_eq]; exact isClopen_univ)
    exact ⟨R, _, j, hj, funext fun x => e.apply_symm_apply (p x)⟩
  | glue g h ih => exact .inr (ih hp hb)

/-- The ball of a part may be reparametrised, so nothing depends on the representative of a blob. -/
theorem hasPart_comp_iff {k : ℕ} {D D' M W : Manifold k} {h : GluingSequence M W} {p : D → W}
    (e : D'.Homeo D) : h.HasPart (p ∘ e) ↔ h.HasPart p := by
  refine ⟨fun hp => ?_, (hasPart_comp_homeo · e)⟩
  have := hasPart_comp_homeo hp e.symm
  rwa [comp_assoc, show e ∘ e.symm = id from funext e.apply_symm_apply] at this

/-- **On a ball, the ball itself can be added** to every configuration. -/
theorem isCut_of_bijective {P : Finset (Blob X)} (hx : S.IsCut Q x)
    (hP : ∀ b ∈ P, b ∈ Q ∨ Bijective b.map) : S.IsCut P x :=
  let ⟨M, h, m, hm, hQ⟩ := hx
  ⟨M, h, m, hm, fun b hb => (hP b hb).elim (hQ b) (hasPart_of_bijective h b.isPart_map.isPL)⟩

/-- A field is not replaced by one with another boundary value. -/
theorem replace_eq_self (hx : S.IsCut Q x) (hb : b ∈ Q) {e : S.Field b.ball}
    (he : S.bd (S.restrict b x) ≠ S.bd e) : S.replace b e x = x :=
  hx.replace_of_ne hb he

/-- **Configurations are glued**: the blobs of `X` are blobs of the manifold `W` glued from `X`, and
if a field on `W` splits along the gluing, and then along a configuration on `X`, then it splits
along the configuration on `W`. -/
theorem exists_glue {W : Manifold (k + 1)} (g : Gluing X W) : ∃ f : Blob X → Blob W,
    (∀ b, ∃ e : (f b).ball.Homeo b.ball, g.proj ∘ b.map ∘ e = (f b).map) ∧
      ∀ {n : ℕ} (S : SystemOfFields n) (Q : Finset (Blob X)) (P : Finset (Blob W)) (x : S.Field X)
        (w : S.Field W), S.Restricts g.proj w x → S.IsCut Q x → ↑P ⊆ f '' Q → S.IsCut P w := by
  obtain ⟨O, j, hj⟩ := Manifold.exists_isSum (X := X) isPL_id injective_id
    (by rw [range_id]; exact isClopen_univ)
  have hg : IsPart g.proj := ⟨X, .glue g (.homeo (.refl _)), .first hj rfl⟩
  choose f e hf using fun b : Blob X => Blob.exists_of_isPart b.isBall_ball (hg.comp b.isPart_map)
  refine ⟨f, fun b => ⟨e b, hf b⟩, fun S Q P x w hw => ?_⟩
  rintro ⟨M, h, m, hm, hQ⟩ hP
  obtain ⟨M', i', j', h', -, -, -, hs, -, hS⟩ := exists_refinement h hj (.glue g (.homeo (.refl _)))
  obtain ⟨m', hm', -⟩ := hS S ⟨w, S.restricts_id w, hw⟩ (S.restricts_id x) hm
  refine ⟨M', h', m', hm', fun b' hb' => ?_⟩
  obtain ⟨b, hb, rfl⟩ := hP hb'
  exact hf b ▸ (hasPart_comp_iff (e b)).2 (hs _ (hQ b hb))

end IsCut

/-! ### Maps to a space -/

section Maps

variable {T : Type} [TopologicalSpace T]

/-- Maps split along every gluing decomposition. -/
theorem splits_maps {k : ℕ} {M W : Manifold k} (h : GluingSequence M W) (w : (maps n T).Field W) :
    (maps n T).Splits h w ⟨w.1.comp ⟨h.proj, h.isPL_proj.continuous⟩, w.2⟩ := by
  induction h with
  | homeo e => exact rfl
  | glue g h ih => exact ⟨_, ih w, rfl⟩

/-- The balls of a gluing decomposition are blobs that form a configuration. -/
theorem exists_isCut {ι : Type*} [Finite ι] {B : ι → Manifold (k + 1)} (hB : ∀ a, (B a).IsBall)
    {p : ∀ a, B a → X} (hp : IsDecomposition p) : ∃ f : ι → Blob X,
    (∀ a, ∃ e : (f a).ball.Homeo (B a), p a ∘ e = (f a).map) ∧
      ∀ (x : (maps n T).Field X) (Q : Finset (Blob X)), ↑Q ⊆ range f → (maps n T).IsCut Q x := by
  choose f e hf using fun a => Blob.exists_of_isPart (hB a) (hp.isPart a)
  refine ⟨f, fun a => ⟨e a, hf a⟩, fun x Q hQ => ?_⟩
  obtain ⟨Z, i, s, hi, hs⟩ := hp
  refine ⟨Z, s, _, splits_maps s x, fun b hb => ?_⟩
  obtain ⟨a, rfl⟩ := hQ hb
  obtain ⟨R, j, hj⟩ := Manifold.exists_isSum (hi.isPL a) (hi.injective a)
    ⟨(isCompact_range (hi.isPL a).continuous).isClosed, hi.isOpen_range a⟩
  exact hf a ▸ (hasPart_comp_iff (e a)).2 (.first hj (funext (hs a)))

/-- Maps split along every blob. -/
theorem isCut_singleton (b : Blob X) (x : (maps n T).Field X) : (maps n T).IsCut {b} x := by
  obtain ⟨M, h, hb⟩ := b.isPart_map
  exact ⟨M, h, _, splits_maps h x, by simpa using hb⟩

/-- The restriction of a map to a blob. -/
theorem restrict_apply (b : Blob X) (x : (maps n T).Field X) (y : b.ball) :
    ((maps n T).restrict b x).1 y = x.1 (b.map y) :=
  congrFun ((isCut_singleton b x).restricts (Finset.mem_singleton_self b)) y

/-- A map with its restriction to a blob replaced. -/
theorem replace_apply (b : Blob X) (x : (maps n T).Field X) {e : (maps n T).Field b.ball}
    (he : ∀ y, e.1 (b.ball.incl y) = x.1 (b.map (b.ball.incl y))) :
    (∀ y, ((maps n T).replace b e x).1 (b.map y) = e.1 y) ∧
      ∀ p ∉ range b.map, ((maps n T).replace b e x).1 p = x.1 p := by
  have hx := isCut_singleton b x
  have hb : Minimal (· ∈ ({b} : Finset (Blob X))) b := by simp [Minimal]
  have he : (maps n T).bd ((maps n T).restrict b x) = (maps n T).bd e := by
    refine (maps n T).restricts_incl_iff.1 (funext fun y => ?_)
    rw [comp_apply, restrict_apply, ← he]
    exact congrFun ((maps n T).restricts_bd e) y
  refine ⟨fun y => by rw [← restrict_apply, hx.restrict_replace_self hb he], fun p hp => ?_⟩
  obtain ⟨R, M, i, j, h, m, m', hij, hi, hm, hm', -, r, hr, hr'⟩ := hx.sameOutside_replace hb e
  obtain ⟨q, rfl⟩ := h.proj_surjective p
  obtain ⟨y, rfl⟩ | ⟨y, rfl⟩ := PLTopology.IsSum.exists_left_or_right hij q
  · exact absurd (hi ▸ mem_range_self y) hp
  · exact (congrFun ((maps n T).restricts_comp hm'.restricts_proj hr') y).symm.trans
      (congrFun ((maps n T).restricts_comp hm.restricts_proj hr) y)

end Maps

/-! ### Labelled points -/

/-- Labelled points do not split along a blob with a point on its boundary. -/
theorem not_isCut {A : Type} [One A] {x : (points (k + 1) A).Field X} {b : Blob X}
    {y : b.ball.boundary} (hy : x.1 (b.map (b.ball.incl y)) ≠ 1) :
    ¬(points (k + 1) A).IsCut {b} x := fun hx =>
  hy ((congrFun (hx.restricts (Finset.mem_singleton_self b)) _).symm.trans
    (apply_incl _ (mem_range_self y)))

/-! ### Blobs in a polytope -/

/-- **Convex blobs**: the polytopes of full dimension in a polytope are blobs, ordered by
inclusion. -/
theorem exists_polytope_blob (Q : Polytope n (k + 1)) :
    ∃ f : {P : Polytope n (k + 1) // P.carrier ⊆ Q.carrier} → Blob Q.toManifold,
      (∀ P, Injective (f P).map ∧ range (f P).map = {x : Q.carrier | x.1 ∈ P.1.carrier}) ∧
        ∀ P P', f P ≤ f P' ↔ P.1.carrier ⊆ P'.1.carrier := by
  choose f e hf using fun P : {P : Polytope n (k + 1) // P.carrier ⊆ Q.carrier} =>
    Blob.exists_of_isPart P.1.isBall (Polytope.isPart_incl P.2)
  have hr (P) : range (f P).map = {x : Q.carrier | x.1 ∈ P.1.carrier} := by
    rw [← hf, (EquivLike.surjective (e P)).range_comp]
    exact range_inclusion P.2
  refine ⟨f, fun P => ⟨hf P ▸ (inclusion_injective P.2).comp (EquivLike.injective (e P)), hr P⟩,
    fun P P' => ⟨fun ⟨t, _, ht⟩ x hx => ?_, fun h => ?_⟩⟩
  · have h := range_comp_subset_range t (f P').map
    rw [ht, hr, hr] at h
    exact h (show (⟨x, P.2 hx⟩ : Q.carrier) ∈ _ from hx)
  · refine ⟨(e P').symm ∘ Polytope.incl h ∘ e P, ((isPart_homeo (e P').symm).comp
      (Polytope.isPart_incl h)).comp (isPart_homeo (e P)), ?_⟩
    rw [← hf, ← hf]
    exact funext fun x => congrArg (Polytope.incl P'.2) ((e P').apply_symm_apply _)

/-- **Two halves of a cube form a configuration** along which all maps split. -/
theorem exists_isCut_halves (k n : ℕ) (T : Type) [TopologicalSpace T] :
    ∃ a b : Blob (cubeManifold (k + 1)), range a.map = {x : cube (k + 1) | x.1 0 ≤ 1 / 2} ∧
      range b.map = {x : cube (k + 1) | 1 / 2 ≤ x.1 0} ∧
        ∀ (x : (maps n T).Field (cubeManifold (k + 1))) (Q : Finset (Blob _)),
          ↑Q ⊆ ({a, b} : Set (Blob _)) → (maps n T).IsCut Q x := by
  let P := cubePolytope (k + 1)
  let l : (Fin (k + 1) → ℝ) →ᵃ[ℝ] ℝ := AffineMap.proj 0 - AffineMap.const ℝ _ (1 / 2)
  have h₁ : ∃ x ∈ P.carrier, 0 < l x := ⟨1, ⟨zero_le_one, le_rfl⟩, by norm_num [l]⟩
  have h₂ : ∃ x ∈ P.carrier, 0 < (-l) x := ⟨0, ⟨le_rfl, zero_le_one⟩, by norm_num [l]⟩
  have hC : ∀ b : Bool, (cond b (P.part l h₁) (P.part (-l) h₂)).carrier ⊆ P.carrier :=
    Bool.rec inter_subset_left inter_subset_left
  obtain ⟨f, hf, h⟩ := exists_isCut (X := cubeManifold (k + 1)) (n := n) (T := T)
    (fun b => (cond b (P.part l h₁) (P.part (-l) h₂)).isBall) (P.isDecomposition_part h₁ h₂ hC)
  have hr (b) : range (f b).map = range (Polytope.incl (hC b)) :=
    let ⟨e, he⟩ := hf b
    (congrArg range he).symm.trans ((EquivLike.surjective e).range_comp _)
  refine ⟨f false, f true, ?_, ?_, fun x Q hQ => h x Q (hQ.trans (by simp))⟩
  · refine (hr false).trans ((range_inclusion (hC false)).trans (Set.ext fun x => ?_))
    show x.1 ∈ P.carrier ∧ 0 ≤ (-l) x.1 ↔ x.1 0 ≤ 1 / 2
    simp [l]
  · refine (hr true).trans ((range_inclusion (hC true)).trans (Set.ext fun x => ?_))
    show x.1 ∈ P.carrier ∧ 0 ≤ l x.1 ↔ 1 / 2 ≤ x.1 0
    simp [l]

/-- **Two opposite quarters of a cube**, which meet only where all four quarters do, form a
configuration along which all maps split. -/
theorem exists_isCut_quarters (k n : ℕ) (T : Type) [TopologicalSpace T] :
    ∃ a b : Blob (cubeManifold (k + 2)),
      range a.map = {x : cube (k + 2) | x.1 0 ≤ 1 / 2 ∧ x.1 1 ≤ 1 / 2} ∧
      range b.map = {x : cube (k + 2) | 1 / 2 ≤ x.1 0 ∧ 1 / 2 ≤ x.1 1} ∧
        ∀ (x : (maps n T).Field (cubeManifold (k + 2))) (Q : Finset (Blob _)),
          ↑Q ⊆ ({a, b} : Set (Blob _)) → (maps n T).IsCut Q x := by
  classical
  let c (i : Fin (k + 2)) : (Fin (k + 2) → ℝ) →ᵃ[ℝ] ℝ := AffineMap.proj i
  let l (i : Fin (k + 2)) := c i - AffineMap.const ℝ _ (1 / 2)
  obtain ⟨ι, _, C, hCP, hC, hL⟩ := (cubePolytope (k + 2)).exists_isDecomposition {l 0, l 1}
  obtain ⟨f, hf, h⟩ := exists_isCut (X := cubeManifold (k + 2)) (n := n) (T := T)
    (fun a => (C a).isBall) hC
  have key (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ∃ a, ∃ z ∈ cube (k + 2),
      (fun _ => t) ∈ closedCell {l 0, l 1} z ∧
        range (f a).map = {x : cube (k + 2) | x.1 ∈ closedCell {l 0, l 1} z} := by
    obtain ⟨a, x, hx⟩ := hC.exists_eq ⟨fun _ => t, fun _ => ht.1, fun _ => ht.2⟩
    obtain ⟨z, hz, hzC⟩ := hL a
    obtain ⟨e, he⟩ := hf a
    have hxt : x.1 = fun _ => t := congrArg Subtype.val hx
    refine ⟨a, z, hz, (hzC.subset (hxt ▸ x.2)).2, ?_⟩
    refine ((congrArg range he).symm.trans ((EquivLike.surjective e).range_comp _)).trans
      ((range_inclusion (hCP a)).trans (Set.ext fun x => ?_))
    show x.1 ∈ (C a).carrier ↔ _
    rw [hzC]
    exact and_iff_right x.2
  obtain ⟨a, z, hz, hza, ha⟩ := key (1 / 4) (by norm_num)
  obtain ⟨b, z', hz', hzb, hb⟩ := key (3 / 4) (by norm_num)
  have h0 (i) (hi : l i ∈ ({l 0, l 1} : Finset _)) : l i z < 0 := lt_of_not_ge fun h => by
    have := (hza _ hi).1 h
    norm_num [l, c] at this
  have h1 (i) (hi : l i ∈ ({l 0, l 1} : Finset _)) : 0 < l i z' := lt_of_not_ge fun h => by
    have := (hzb _ hi).2 h
    norm_num [l, c] at this
  refine ⟨f a, f b, ha.trans (Set.ext fun x => ?_), hb.trans (Set.ext fun x => ?_),
    fun x Q hQ => h x Q (hQ.trans (by simp [insert_subset_iff]))⟩
  · have h := h0 0 (by simp)
    have h' := h0 1 (by simp)
    show (∀ m ∈ ({l 0, l 1} : Finset _), _) ↔ _
    rw [Finset.forall_mem_insert]
    simp [h.le, h.not_ge, h'.le, h'.not_ge]
    simp [l, c]
  · have h := h1 0 (by simp)
    have h' := h1 1 (by simp)
    show (∀ m ∈ ({l 0, l 1} : Finset _), _) ↔ _
    rw [Finset.forall_mem_insert]
    simp [h.le, h.not_ge, h'.le, h'.not_ge]
    simp [l, c]

/-- **Overlapping blobs form no configuration.** -/
theorem exists_forall_not_isCut (k : ℕ) : ∃ (X : Manifold (k + 1)) (a b : Blob X),
    ∀ {n : ℕ} (S : SystemOfFields n) (Q : Finset (Blob X)) (x : S.Field X), a ∈ Q → b ∈ Q →
      ¬S.IsCut Q x := by
  let Q := cubePolytope (k + 1)
  let l (c d : ℝ) : (Fin (k + 1) → ℝ) →ᵃ[ℝ] ℝ := c • AffineMap.proj 0 - AffineMap.const ℝ _ d
  have h1 : ∃ x ∈ Q.carrier, 0 < l 3 1 x := ⟨1, ⟨zero_le_one, le_rfl⟩, by norm_num [l]⟩
  have h2 : ∃ x ∈ Q.carrier, 0 < l (-3) (-2) x := ⟨0, ⟨le_rfl, zero_le_one⟩, by norm_num [l]⟩
  obtain ⟨f, hf, hle⟩ := exists_polytope_blob Q
  refine ⟨_, f ⟨Q.part _ h1, inter_subset_left⟩, f ⟨Q.part _ h2, inter_subset_left⟩,
    fun S R x ha hb hx => ?_⟩
  have h0 : (0 : Fin (k + 1) → ℝ) ∈ Q.carrier := ⟨le_rfl, zero_le_one⟩
  have h1' : (1 : Fin (k + 1) → ℝ) ∈ Q.carrier := ⟨zero_le_one, le_rfl⟩
  obtain h | h | h := le_or_le_or_disjoint hx ha hb
  · have := ((hle _ _).1 h ⟨h1', by norm_num [l]⟩).2
    norm_num [l] at this
  · have := ((hle _ _).1 h ⟨h0, by norm_num [l]⟩).2
    norm_num [l] at this
  · let p : Q.carrier := ⟨fun _ => 1 / 2, fun _ => by norm_num, fun _ => by norm_num⟩
    have key {c d : ℝ} (h : ∃ x ∈ Q.carrier, 0 < l c d x) (hp : 0 < l c d p.1) :
        p ∈ interior {x : Q.carrier | x.1 ∈ (Q.part (l c d) h).carrier} :=
      mem_interior.2 ⟨{x | 0 < l c d x.1}, fun x hx => ⟨x.2, show 0 ≤ l c d x.1 from le_of_lt hx⟩,
        isOpen_lt continuous_const ((l c d).continuous_of_finiteDimensional.comp
          continuous_subtype_val), hp⟩
    rw [(hf _).2, (hf _).2] at h
    exact disjoint_left.1 h (key h1 (by norm_num [l, p])) (key h2 (by norm_num [l, p]))

end PLBlob.PLBlobsSanity

end
