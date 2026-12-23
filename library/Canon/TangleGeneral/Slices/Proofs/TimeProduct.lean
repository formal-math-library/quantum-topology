import Canon.Lemmas.Bordism.Higher.IntervalProduct

/-!
# The product of a family of embedded bordisms with a new last time

A family of `n`-dimensional bordisms in `ℝ^r × ℝ^d` and a family of intervals in a new last
direction give the family of `(n + 1)`-dimensional bordisms in `ℝ^r × ℝ^(d+1)` that consists of
the points of the boxes whose other coordinates form a point of the given family.  This is
`HigherBord.PBordSimplex.timesInterval` with intervals that may vary in the parameter and among
each other.

## Main definitions

* `TangleGeneral.Slices.timeProduct σ J`: the product.

## Main results

* `TangleGeneral.Slices.timeProduct_reindex`, `timeProduct_spatial`: naturality.
* `TangleGeneral.Slices.isSubmersiveOnAt_timeSet_last`: there is no critical point of the new
  time.
-/

open HigherBord

noncomputable section

namespace TangleGeneral.Slices

variable {r n d l m : ℕ} {K K' : Fin (d + 1) → ℕ}

/-- The points of the boxes over the intervals `I` and `J` whose first coordinates form a point
of `M`. -/
def timeSet (M : Set (Total r d l)) (I : ∀ i : Fin d, IntSimplex (K i.castSucc) l)
    (J : IntSimplex (K (Fin.last d)) l) : Set (Total r (d + 1) l) :=
  {x | Total.initBox x ∈ M ∧ x.2 ∈ boxFamily (IntSimplex.snocFamily I J)}

variable (σ : PBordSimplex r n d (fun i => K i.castSucc) l) (J : IntSimplex (K (Fin.last d)) l)

/-- The product keeps the image in the space coordinates bounded. -/
theorem timeSet_isBounded : Bornology.IsBounded (Prod.fst '' timeSet σ.M σ.I J) :=
  σ.isBounded.subset (by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨Total.initBox x, hx.1, rfl⟩)

/-- The product is closed in the boxes. -/
theorem timeSet_isClosed (x : Total r (d + 1) l) (hx : x ∈ closure (timeSet σ.M σ.I J))
    (hbox : x.2 ∈ boxFamily (IntSimplex.snocFamily σ.I J)) : x ∈ timeSet σ.M σ.I J :=
  ⟨σ.isClosed _ (Total.continuous_initBox.closure_preimage_subset σ.M
    (closure_mono (fun _ hy => hy.1) hx)) ((mem_boxFamily_snocFamily _ _ _).1 hbox).1, hbox⟩

/-- Submersivity passes to the product when every vector of the new target is the value of a
vector over a suitable one of the old target, with a suitable last time. -/
theorem isSubmersiveOnAt_timeSet {c c' : ℕ} (hc : c' = c + 1) {G G' : Type*} [AddCommGroup G]
    [Module ℝ G] [AddCommGroup G'] [Module ℝ G'] {p : Ambient r d l →ₗ[ℝ] G} {T : Submodule ℝ G}
    {p' : Ambient r (d + 1) l →ₗ[ℝ] G'} {T' : Submodule ℝ G'} {x : Total r (d + 1) l}
    (hx : x ∈ timeSet σ.M σ.I J)
    (h : IsSubmersiveOnAt c (Total.toAmbient '' σ.M) p T x.initBox.toAmbient)
    (hp : ∀ w' ∈ T', ∃ w ∈ T, ∃ t : ℝ, ∀ e : Ambient r d l, p e = w →
      p' (Ambient.addBox t e) = w')
    (hp' : ∀ e, p (Ambient.initBox r d l e) ∈ T → p' e ∈ T') :
    IsSubmersiveOnAt c' (Total.toAmbient '' timeSet σ.M σ.I J) p' T' x.toAmbient := by
  obtain ⟨W, hW, hWI⟩ := exists_isOpen_ambient_box r (IntSimplex.snocFamily σ.I J)
  have h' : IsSubmersiveOnAt c' (Ambient.initBox r d l ⁻¹' (Total.toAmbient '' σ.M)) p' T'
      x.toAmbient := by
    refine IsSubmersiveOnAt.preimage_linear (Ambient.initBox r d l) ?_ h ?_ ?_ hp'
    · rw [finrank_ambient, finrank_ambient]
      omega
    · intro S _ y
      exact ⟨Ambient.addBox 0 y, 0, S.zero_mem, by rw [Ambient.initBox_addBox, add_zero]⟩
    · intro S hS w' hw'
      obtain ⟨w, hw, t, ht⟩ := hp w' hw'
      obtain ⟨e, he, hpe⟩ := hS w hw
      exact ⟨Ambient.addBox t e, by rw [Ambient.initBox_addBox]; exact he, ht e hpe⟩
  refine h'.congr_inter hW ((hWI x).2 hx.2) ?_
  ext z
  constructor
  · rintro ⟨⟨y, hy, hyz⟩, hz⟩
    have h₁ : y.1 = z.1 := congrArg Prod.fst hyz
    have h₂ : y.2.1 = fun i => z.2.1 i.castSucc := congrArg (fun q => q.2.1) hyz
    have h₃ : y.2.2.1 = z.2.2 := congrArg (fun q => q.2.2) hyz
    have he : Total.toAmbient ((z.1, z.2.1, y.2.2) : Total r (d + 1) l) = z :=
      Prod.ext rfl (Prod.ext rfl h₃)
    have hy' : Total.initBox (z.1, z.2.1, y.2.2) = y := Prod.ext h₁.symm (Prod.ext h₂.symm rfl)
    exact ⟨⟨_, ⟨hy'.symm ▸ hy, (hWI (z.1, z.2.1, y.2.2)).1 (he.symm ▸ hz)⟩, he⟩, hz⟩
  · rintro ⟨⟨y, hy, rfl⟩, hz⟩
    exact ⟨⟨y.initBox, hy.1, rfl⟩, hz⟩

/-- The product is submersive onto the new time and the parameters at all of its points: it has
no critical point of that time. -/
theorem isSubmersiveOnAt_timeSet_last {x : Total r (d + 1) l} (hx : x ∈ timeSet σ.M σ.I J) :
    IsSubmersiveOnAt (n + 1 + l) (Total.toAmbient '' timeSet σ.M σ.I J)
      (cutProj r (d + 1) l (Fin.last d)) (Submodule.prod ⊤ (simplexDirection l)) x.toAmbient := by
  refine isSubmersiveOnAt_timeSet σ J (by omega) hx (σ.submersion _ hx.1)
    (fun w' hw' => ⟨w'.2, (Submodule.mem_prod.1 hw').2, w'.1 ⟨Fin.last d, le_rfl⟩,
      fun e he => Prod.ext (funext fun j => ?_) he⟩) fun _ he => ⟨trivial, he⟩
  obtain ⟨j, hj⟩ := j
  obtain rfl : j = Fin.last d := le_antisymm (Fin.le_last j) hj
  simp [cutProj, Ambient.addBox]

/-- The product of a family of embedded bordisms with intervals in a new last time. -/
def timeProduct : PBordSimplex r (n + 1) (d + 1) K l where
  I := IntSimplex.snocFamily σ.I J
  M := timeSet σ.M σ.I J
  subset_box _ hx := hx.2
  isBounded := timeSet_isBounded σ J
  isClosed := timeSet_isClosed σ J
  proper _ hK hKc :=
    isCompact_inter_preimage_of_isBounded (timeSet_isBounded σ J) (timeSet_isClosed σ J) hK hKc
  submersion _ hx :=
    isSubmersiveOnAt_timeSet σ J (by omega) hx (σ.submersion _ hx.1)
      (fun w' hw' => ⟨w', hw', 0, fun _ he => he⟩) fun _ he => he
  cut_submersive i := by
    refine Fin.lastCases ?_ (fun i => ?_) i
    · exact fun _ x hx _ _ => isSubmersiveOnAt_timeSet_last σ J hx
    · intro j x hx h1 h2
      rw [IntSimplex.snocFamily_castSucc] at h1 h2
      refine isSubmersiveOnAt_timeSet σ J (by omega) hx (σ.cut_submersive i j _ hx.1 h1 h2)
        (fun w' hw' => ⟨(fun j => w'.1 ⟨j.1.castSucc, Fin.castSucc_le_castSucc_iff.2 j.2⟩, w'.2),
          Submodule.mem_prod.2 ⟨Submodule.mem_top, (Submodule.mem_prod.1 hw').2⟩,
          w'.1 ⟨Fin.last d, Fin.le_last _⟩, fun e he => ?_⟩) fun _ he => ⟨trivial, he.2⟩
      have he1 : (fun j : {j : Fin d // i ≤ j} => e.2.1 j.1) =
          fun j => w'.1 ⟨j.1.castSucc, Fin.castSucc_le_castSucc_iff.2 j.2⟩ := congrArg Prod.fst he
      refine Prod.ext (funext fun j => ?_) (congrArg Prod.snd he :)
      obtain ⟨j, hj⟩ := j
      revert hj
      refine Fin.lastCases ?_ (fun j => ?_) j
      · intro hj
        simp [cutProj, Ambient.addBox]
      · intro hj
        have := congrFun he1 ⟨j, Fin.castSucc_le_castSucc_iff.1 hj⟩
        simpa [cutProj, Ambient.addBox] using this

/-- The intervals of the product in the old directions. -/
@[simp]
theorem timeProduct_I_castSucc (i : Fin d) : (timeProduct σ J).I i.castSucc = σ.I i :=
  IntSimplex.snocFamily_castSucc σ.I J i

/-- The intervals of the product in the new direction. -/
@[simp]
theorem timeProduct_I_last : (timeProduct σ J).I (Fin.last d) = J :=
  IntSimplex.snocFamily_last σ.I J

/-- The points of the product. -/
theorem mem_timeProduct {x : Total r (d + 1) l} :
    x ∈ (timeProduct σ J).M ↔
      x.initBox ∈ σ.M ∧ J.a 0 x.2.2 < x.2.1 (Fin.last d) ∧
        x.2.1 (Fin.last d) < J.b (Fin.last _) x.2.2 :=
  ⟨fun h => ⟨h.1, ((mem_boxFamily_snocFamily _ _ _).1 h.2).2⟩,
    fun h => ⟨h.1, (mem_boxFamily_snocFamily _ _ _).2 ⟨σ.subset_box _ h.1, h.2⟩⟩⟩

/-- Products commute with selecting intervals. -/
theorem timeProduct_reindex (g : ∀ i : Fin (d + 1), Fin (K' i + 1) →o Fin (K i + 1)) :
    (timeProduct σ J).reindex g =
      timeProduct (σ.reindex fun i => g i.castSucc) (J.reindex (g (Fin.last d))) := by
  refine PBordSimplex.ext (funext fun i => ?_) (Set.ext fun x => ?_)
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · simp [timeProduct, PBordSimplex.reindex]
    · simp [timeProduct, PBordSimplex.reindex]
  · change x ∈ timeSet σ.M σ.I J ∧ x.2 ∈ boxFamily _ ↔
      (x.initBox ∈ σ.M ∧ _) ∧ x.2 ∈ boxFamily _
    constructor
    · rintro ⟨⟨h, -⟩, h'⟩
      have h₂ : x.2 ∈ boxFamily (IntSimplex.snocFamily
          (fun i => (σ.I i).reindex (g i.castSucc)) (J.reindex (g (Fin.last d)))) := by
        convert h' using 2
        funext i
        refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [timeProduct]
      exact ⟨⟨h, ((mem_boxFamily_snocFamily _ _ _).1 h₂).1⟩, h₂⟩
    · rintro ⟨⟨h, -⟩, h'⟩
      obtain ⟨-, h₁, h₂⟩ := (mem_boxFamily_snocFamily _ _ _).1 h'
      refine ⟨⟨h, (mem_boxFamily_snocFamily _ _ _).2 ⟨σ.subset_box _ h,
        (J.a_mono 0 (g (Fin.last d) 0) (Fin.zero_le _) _).trans_lt h₁,
        h₂.trans_le (J.b_mono _ _ (Fin.le_last _) _)⟩⟩, ?_⟩
      convert h' using 2
      funext i
      refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [timeProduct, PBordSimplex.reindex]

/-- Products commute with maps of parameters. -/
theorem timeProduct_spatial (f : Fin (m + 1) → Fin (l + 1)) :
    (timeProduct σ J).spatial f = timeProduct (σ.spatial f) (J.spatial f) := by
  refine PBordSimplex.ext (funext fun i => ?_) (Set.ext fun x => ?_)
  · refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [timeProduct, PBordSimplex.spatial]
  · change Total.map f x ∈ timeSet σ.M σ.I J ↔ x ∈ timeSet _ _ _
    exact (mem_timeProduct σ J).trans (mem_timeProduct (σ.spatial f) (J.spatial f)).symm

end TangleGeneral.Slices
