import Canon.Lemmas.Links2.FramedFunction.Family
import Canon.Lemmas.Links2.IndexFiltration.Tuple
import Canon.Lemmas.Tangle.Higher.Colimit.Family

/-!
# The index filtration

The bordisms with a framed function are filtered by the indices of the critical points.  In the
stage `k` the function is `k`-typical.  For negative `k` it has no critical points, and from the
dimension on every framed function is allowed.  The bordisms are embedded in `ℝ^∞ × ℝ^(d+1)` and run
in the `d + 1` times of this space.  Where they are cut their function is the last time, and
elsewhere it is free.

## Main definitions

* `Published2.IndexFiltration.TypicalTuple n d k m K l`: the families of tuples of disjoint bordisms
  with a `k`-typical framed function.
* `Published2.IndexFiltration.stage n d k`: the stage `k` of the index filtration.
-/

open CategoryTheory HigherBord Opposite

noncomputable section

namespace Published2.IndexFiltration

variable {n d l l' l'' m m' m'' : ℕ} {k : ℤ}

section Tuple

variable {K K' K'' : Fin d → ℕ}

/-- The union of the bordisms of a tuple. -/
def total (p : StablePBordTuple n d m K l) : Set (TotalInf d l) :=
  ⋃ β, p.1.2 β

/-- The bordisms of the tuple `q` form an open part of those of the tuple `p`, and the intervals of
`q` are intervals of `p`. -/
def IsPart (q : StablePBordTuple n d m' K' l) (p : StablePBordTuple n d m K l) : Prop :=
  (∃ O, IsOpen O ∧ total q = total p ∩ O) ∧
    ∀ i j, ∃ j', (q.1.1 i).a j = (p.1.1 i).a j' ∧ (q.1.1 i).b j = (p.1.1 i).b j'

/-- A part of a tuple is a subset. -/
theorem IsPart.subset {q : StablePBordTuple n d m' K' l} {p : StablePBordTuple n d m K l}
    (h : IsPart q p) : total q ⊆ total p := by
  obtain ⟨⟨O, -, hO⟩, -⟩ := h
  exact hO.trans_subset Set.inter_subset_left

/-- A part of a part is a part. -/
theorem IsPart.trans {s : StablePBordTuple n d m'' K'' l} {q : StablePBordTuple n d m' K' l}
    {p : StablePBordTuple n d m K l} (hs : IsPart s q) (hq : IsPart q p) : IsPart s p := by
  obtain ⟨⟨O, hO, hsO⟩, hsI⟩ := hs
  obtain ⟨⟨O', hO', hqO'⟩, hqI⟩ := hq
  refine ⟨⟨O' ∩ O, hO'.inter hO, by rw [hsO, hqO', Set.inter_assoc]⟩, fun i j => ?_⟩
  obtain ⟨j', ha, hb⟩ := hsI i j
  exact (hqI i j').imp fun _ h => ⟨ha.trans h.1, hb.trans h.2⟩

/-- The bordisms over the box of chosen intervals are a part. -/
theorem isPart_reindex (g : ∀ i, Fin (K' i + 1) →o Fin (K i + 1)) (p : StablePBordTuple n d m K l) :
    IsPart (p.reindex g) p :=
  ⟨⟨_, (isOpen_boxes _).preimage continuous_snd, (Set.iUnion_inter _ _).symm⟩,
    fun i j => ⟨g i j, rfl, rfl⟩⟩

/-- The bordisms that a map of pointed sets keeps are a part. -/
theorem isPart_gamma (φ : Fin (m + 1) → Fin (m' + 1)) (p : StablePBordTuple n d m K l) :
    IsPart (p.gamma φ) p := by
  obtain ⟨O, hO, h⟩ := exists_isOpen_iUnion_inter p {β | φ β.succ ≠ 0}
  refine ⟨⟨O, hO, Eq.trans ?_ h⟩, fun i j => ⟨j, rfl, rfl⟩⟩
  ext x
  simp only [total, StablePBordTuple.gamma, Set.mem_iUnion, exists_prop, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨j, β, hj, hx⟩
    exact ⟨β, hj ▸ Fin.succ_ne_zero j, hx⟩
  · rintro ⟨β, hβ, hx⟩
    obtain ⟨j, hj⟩ := Fin.exists_succ_eq.2 hβ
    exact ⟨j, β, hj.symm, hx⟩

end Tuple

/-- A smooth family over the extended `l`-simplex of `m`-tuples of disjoint `n`-dimensional
bordisms, with a **`k`-typical framed function** on them.

The bordisms are embedded in `ℝ^∞ × ℝ^(d+1)`, with `K i + 1` intervals in the direction `i` over
which they are cut.  The framed function consists of a function `f` and of the vectors
`v x 0, v x 1, …` at the points `x`, which frame the critical points.

See more: lurie-classification-tft-cobordism-hypothesis p.74
See more: lurie-classification-tft-cobordism-hypothesis p.71
Convention: in the source a bordism has the ends X and X', the function has the values 0 and 1 exactly there, and on the part M × [0, 1] of the boundary it is the time; here the bordisms continue over the intervals, and the function is the last time there. -/
@[ext]
structure TypicalTuple (n d : ℕ) (k : ℤ) (m : ℕ) (K : Fin (d + 1) → ℕ) (l : ℕ) where
  /-- The bordisms, with their intervals. -/
  bordisms : StablePBordTuple n (d + 1) m K l
  /-- The function. -/
  f : TotalInf (d + 1) l → ℝ
  /-- The vectors of the frames. -/
  v : TotalInf (d + 1) l → ℕ → (ℕ → ℝ) × (Fin (d + 1) → ℝ)
  /-- The function is extended by zero. -/
  support_f : Function.support f ⊆ total bordisms
  /-- The vectors are extended by zero. -/
  support_v : Function.support v ⊆ total bordisms
  /-- In some `ℝ^r × ℝ^(d+1)` they are a family of `k`-typical framed functions. -/
  isTypicalFamily : ∃ (r : ℕ) (M : Set (Total r (d + 1) l))
    (w : Total r (d + 1) l → ℕ → (Fin r → ℝ) × (Fin (d + 1) → ℝ)),
      Total.toInf '' M = total bordisms ∧
        (∀ x ∈ M, ∀ i, v x.toInf i = (extendZero r (w x i).1, (w x i).2)) ∧
          FramedFunction.IsTypicalFamily n k M (f ∘ Total.toInf) w
  /-- Over the intervals of all directions the function is the last time. -/
  eq_last : ∀ x ∈ total bordisms, ∀ i j, (bordisms.1.1 i).a j x.2.2 ≤ x.2.1 i →
    x.2.1 i ≤ (bordisms.1.1 i).b j x.2.2 → f x = x.2.1 (Fin.last d)
  /-- Before an interval of the last direction the function has smaller values. -/
  lt_a : ∀ x ∈ total bordisms, ∀ j, x.2.1 (Fin.last d) < (bordisms.1.1 (Fin.last d)).a j x.2.2 →
    f x < (bordisms.1.1 (Fin.last d)).a j x.2.2
  /-- After an interval of the last direction the function has larger values. -/
  b_lt : ∀ x ∈ total bordisms, ∀ j, (bordisms.1.1 (Fin.last d)).b j x.2.2 < x.2.1 (Fin.last d) →
    (bordisms.1.1 (Fin.last d)).b j x.2.2 < f x

namespace TypicalTuple

variable {K K' K'' : Fin (d + 1) → ℕ} (p : TypicalTuple n d k m K l)

/-- The framed function on a part of the bordisms. -/
def restrict (q : StablePBordTuple n (d + 1) m' K' l) (hq : IsPart q p.bordisms) :
    TypicalTuple n d k m' K' l where
  bordisms := q
  f := (total q).indicator p.f
  v := (total q).indicator p.v
  support_f := Set.support_indicator_subset
  support_v := Set.support_indicator_subset
  isTypicalFamily := by
    obtain ⟨⟨O, hO, hqO⟩, -⟩ := hq
    obtain ⟨r, M, w, hM, hw, h⟩ := p.isTypicalFamily
    have hMO : Total.toInf '' (M ∩ Total.toInf ⁻¹' O) = total q := by
      rw [Set.image_inter_preimage, hM, hqO]
    have hx {x} (hx : x ∈ M ∩ Total.toInf ⁻¹' O) : x.toInf ∈ total q := hMO ▸ ⟨x, hx, rfl⟩
    refine ⟨r, M ∩ Total.toInf ⁻¹' O, w, hMO, fun x hxM i => ?_,
      h.restrict (hO.preimage continuous_toInf) (fun x hxM => ?_) fun x _ => rfl⟩
    · rw [Set.indicator_of_mem (hx hxM), hw x hxM.1]
    · exact (Set.indicator_of_mem (hx hxM) _).symm
  eq_last x hx i j h1 h2 := by
    obtain ⟨j', ha, hb⟩ := hq.2 i j
    rw [Set.indicator_of_mem hx]
    exact p.eq_last x (hq.subset hx) i j' (ha ▸ h1) (hb ▸ h2)
  lt_a x hx j h := by
    obtain ⟨j', ha, -⟩ := hq.2 (Fin.last d) j
    rw [Set.indicator_of_mem hx, ha]
    exact p.lt_a x (hq.subset hx) j' (ha ▸ h)
  b_lt x hx j h := by
    obtain ⟨j', -, hb⟩ := hq.2 (Fin.last d) j
    rw [Set.indicator_of_mem hx, hb]
    exact p.b_lt x (hq.subset hx) j' (hb ▸ h)

/-- The spatial structure map: the pullback along the map of extended simplices induced by `φ`. -/
def spatial (φ : Fin (l' + 1) → Fin (l + 1)) : TypicalTuple n d k m K l' :=
  have h : total (p.bordisms.spatial φ) = TotalInf.map φ ⁻¹' total p.bordisms :=
    Set.preimage_iUnion.symm
  { bordisms := p.bordisms.spatial φ
    f := p.f ∘ TotalInf.map φ
    v := p.v ∘ TotalInf.map φ
    support_f := fun x hx => h ▸ p.support_f hx
    support_v := fun x hx => h ▸ p.support_v hx
    isTypicalFamily := by
      obtain ⟨r, M, w, hM, hw, hf⟩ := p.isTypicalFamily
      refine ⟨r, Total.map φ ⁻¹' M, w ∘ Total.map φ, ?_, fun x hx => hw _ hx, hf.preimage φ⟩
      rw [Total.toInf_image_preimage_map, hM, h]
    eq_last := fun x hx => p.eq_last (TotalInf.map φ x) (h.subset hx)
    lt_a := fun x hx => p.lt_a (TotalInf.map φ x) (h.subset hx)
    b_lt := fun x hx => p.b_lt (TotalInf.map φ x) (h.subset hx) }

/-- The simplicial structure map: the restriction to the part over the box of chosen intervals. -/
def reindex (g : ∀ i, Fin (K' i + 1) →o Fin (K i + 1)) : TypicalTuple n d k m K' l :=
  p.restrict (p.bordisms.reindex g) (isPart_reindex g _)

/-- The action of a map of pointed sets: the restriction to the unions of bordisms over its
fibres. -/
def gamma (φ : Fin (m + 1) → Fin (m' + 1)) : TypicalTuple n d k m' K l :=
  p.restrict (p.bordisms.gamma φ) (isPart_gamma φ _)

/-- The spatial structure map of the identity is the identity. -/
theorem spatial_id : p.spatial id = p := by
  have h (x : TotalInf (d + 1) l) : TotalInf.map id x = x :=
    Prod.ext rfl (Prod.ext rfl (ExtSimplex.map_id _))
  exact TypicalTuple.ext (StablePBordTuple.spatial_id _) (funext fun x => congrArg p.f (h x))
    (funext fun x => congrArg p.v (h x))

/-- The spatial structure map of a composite is the composite of the spatial structure maps. -/
theorem spatial_comp (φ : Fin (l'' + 1) → Fin (l' + 1)) (ψ : Fin (l' + 1) → Fin (l + 1)) :
    p.spatial (ψ ∘ φ) = (p.spatial ψ).spatial φ := by
  have h (x : TotalInf (d + 1) l'') : TotalInf.map (ψ ∘ φ) x = TotalInf.map ψ (TotalInf.map φ x) :=
    Prod.ext rfl (Prod.ext rfl (ExtSimplex.map_comp _ _ _))
  exact TypicalTuple.ext (StablePBordTuple.spatial_comp _ _ _)
    (funext fun x => congrArg p.f (h x)) (funext fun x => congrArg p.v (h x))

variable {p}

/-- The restriction to all bordisms changes nothing. -/
theorem restrict_self {q : StablePBordTuple n (d + 1) m K l} (h : q = p.bordisms) (hq) :
    p.restrict q hq = p := by
  subst h
  exact TypicalTuple.ext rfl (Set.indicator_eq_self.2 p.support_f)
    (Set.indicator_eq_self.2 p.support_v)

/-- A restriction in two steps. -/
theorem restrict_restrict {q : StablePBordTuple n (d + 1) m' K' l}
    {s t : StablePBordTuple n (d + 1) m'' K'' l} (h : s = t) (hq : IsPart q p.bordisms)
    (hs : IsPart s q) (ht) : (p.restrict q hq).restrict s hs = p.restrict t ht := by
  subst h
  have h1 := Set.inter_eq_left.2 hs.subset
  exact TypicalTuple.ext rfl
    ((Set.indicator_indicator _ _ _).trans (congrArg (fun S => Set.indicator S p.f) h1))
    ((Set.indicator_indicator _ _ _).trans (congrArg (fun S => Set.indicator S p.v) h1))

/-- The spatial structure maps are compatible with restrictions. -/
theorem spatial_restrict {q : StablePBordTuple n (d + 1) m' K' l} (φ : Fin (l' + 1) → Fin (l + 1))
    {s : StablePBordTuple n (d + 1) m' K' l'} (h : q.spatial φ = s) (hq hs) :
    (p.restrict q hq).spatial φ = (p.spatial φ).restrict s hs := by
  subst h
  have h1 : TotalInf.map φ ⁻¹' total q = total (q.spatial φ) := Set.preimage_iUnion
  exact TypicalTuple.ext rfl
    (funext fun _ => (Set.indicator_comp_right _).symm.trans
      (congrFun (congrArg (fun S => Set.indicator S (p.f ∘ TotalInf.map φ)) h1) _))
    (funext fun _ => (Set.indicator_comp_right _).symm.trans
      (congrFun (congrArg (fun S => Set.indicator S (p.v ∘ TotalInf.map φ)) h1) _))

variable (p)

/-- Selecting all intervals changes nothing. -/
theorem reindex_id : p.reindex (fun _ => OrderHom.id) = p :=
  restrict_self (StablePBordTuple.reindex_id _) _

/-- Selecting intervals in two steps is selecting along the composite. -/
theorem reindex_comp (g : ∀ i, Fin (K' i + 1) →o Fin (K i + 1))
    (h : ∀ i, Fin (K'' i + 1) →o Fin (K' i + 1)) :
    (p.reindex g).reindex h = p.reindex fun i => (g i).comp (h i) :=
  restrict_restrict (StablePBordTuple.reindex_comp g h _) _ _ _

/-- The spatial and the simplicial structure maps commute. -/
theorem spatial_reindex (φ : Fin (l' + 1) → Fin (l + 1))
    (g : ∀ i, Fin (K' i + 1) →o Fin (K i + 1)) :
    (p.reindex g).spatial φ = (p.spatial φ).reindex g :=
  spatial_restrict φ (StablePBordTuple.spatial_reindex φ g _) _ _

/-- The identity of `⟨m⟩` acts as the identity. -/
theorem gamma_id : p.gamma id = p :=
  restrict_self (StablePBordTuple.gamma_id _) _

/-- The action of pointed maps is compatible with composition. -/
theorem gamma_comp (φ : Fin (m + 1) → Fin (m' + 1)) (ψ : Fin (m' + 1) → Fin (m'' + 1))
    (hψ : ψ 0 = 0) : p.gamma (ψ ∘ φ) = (p.gamma φ).gamma ψ :=
  (restrict_restrict (StablePBordTuple.gamma_comp φ ψ hψ _).symm _ _ _).symm

/-- The action of pointed maps commutes with the spatial structure maps. -/
theorem gamma_spatial (φ : Fin (m + 1) → Fin (m' + 1)) (e : Fin (l' + 1) → Fin (l + 1)) :
    (p.spatial e).gamma φ = (p.gamma φ).spatial e :=
  (spatial_restrict e (StablePBordTuple.gamma_spatial φ e _).symm _ _).symm

/-- The action of pointed maps commutes with the simplicial structure maps. -/
theorem gamma_reindex (φ : Fin (m + 1) → Fin (m' + 1)) (g : ∀ i, Fin (K' i + 1) →o Fin (K i + 1)) :
    (p.reindex g).gamma φ = (p.gamma φ).reindex g :=
  (restrict_restrict (StablePBordTuple.gamma_reindex φ g _) _ _
    ((isPart_reindex g _).trans (isPart_gamma φ _))).trans (restrict_restrict rfl _ _ _).symm

end TypicalTuple

/-- The stage `k` of the **index filtration**: bordisms with a `k`-typical framed function, with the
disjoint union as symmetric monoidal structure, as a `Γ`-object in `(d + 1)`-uple simplicial spaces.

The simplices of the level `K` of its value at `⟨m⟩` are the families of `m`-tuples of disjoint
`n`-dimensional bordisms with a `k`-typical framed function.  Framed functions are pulled back along
the maps of the parameters, and restricted to the bordisms between chosen intervals and to the
unions of bordisms that a map of pointed sets forms.

See more: lurie-classification-tft-cobordism-hypothesis p.74
See more: lurie-classification-tft-cobordism-hypothesis p.73
Convention: the source's case is n = d + 1; as for the bordisms without functions, `HigherBord.PBordGamma`, its (∞, n)-category arises from this Γ-object by completion. -/
def stage (n d : ℕ) (k : ℤ) :
    HigherCat.SegalGamma ⥤ (Fin (d + 1) → SimplexCategory)ᵒᵖ ⥤ SSet.{0} where
  obj m :=
    { obj := fun K =>
        { obj := fun L => TypicalTuple n d k m (fun i => (K.unop i).len) L.unop.len
          map := fun f => TypeCat.ofHom fun p => p.spatial f.unop.toOrderHom
          map_id := fun L => by
            ext p : 3
            exact TypicalTuple.spatial_id p
          map_comp := fun f g => by
            ext p : 3
            exact TypicalTuple.spatial_comp p g.unop.toOrderHom f.unop.toOrderHom }
      map := fun g =>
        { app := fun L => TypeCat.ofHom fun p => p.reindex fun i => (g.unop i).toOrderHom
          naturality := fun L L' f => by
            ext p : 3
            exact (TypicalTuple.spatial_reindex p f.unop.toOrderHom
              fun i => (g.unop i).toOrderHom).symm }
      map_id := fun K => by
        ext L p : 4
        exact TypicalTuple.reindex_id p
      map_comp := fun g h => by
        ext L p : 4
        exact (TypicalTuple.reindex_comp p (fun i => (g.unop i).toOrderHom)
          fun i => (h.unop i).toOrderHom).symm }
  map f :=
    { app := fun K =>
        { app := fun L => TypeCat.ofHom fun p => p.gamma f.hom.toFun
          naturality := fun L L' e => by
            ext p : 3
            exact TypicalTuple.gamma_spatial p f.hom.toFun e.unop.toOrderHom }
      naturality := fun K K' g => by
        ext L p : 4
        exact TypicalTuple.gamma_reindex p f.hom.toFun fun i => (g.unop i).toOrderHom }
  map_id m := by
    ext K L p : 6
    exact TypicalTuple.gamma_id p
  map_comp f g := by
    ext K L p : 6
    exact TypicalTuple.gamma_comp p f.hom.toFun g.hom.toFun g.hom.map_point

end Published2.IndexFiltration
