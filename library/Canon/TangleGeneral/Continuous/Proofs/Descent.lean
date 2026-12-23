import Canon.Bridge.Proofs.HigherBord.Comparison.FramedMember
import Canon.Bridge.Proofs.HigherBord.Families.FramedSmooth
import Canon.Lemmas.Bordism.Higher.Cup
import Canon.Lemmas.Tangle.Higher.Colimit.EquivalenceFibre
import Canon.TangleGeneral.Continuous.Proofs.Path

/-!
# Simplices of bordisms in the times alone

An embedded bordism in the times alone is a tuple of one family without heights, and these are all
of them: heights that vanish can be forgotten one at a time. The same holds for families over a
space of parameters. The normal plane of a fibre is the orthogonal complement of the tangent
space of the family, read in the times.

## Main definitions

* `TangleGeneral.Continuous.stableTuple σ`: the tuple of a simplex in the times alone.

## Main results

* `TangleGeneral.Continuous.existsUnique_stableTuple_eq`: these are the tuples without heights.
* `TangleGeneral.Continuous.gaussPlane_fibre_eq`: the normal planes of the fibres.
-/

open Set Canon.Bordism HigherBord HigherTangle

noncomputable section

namespace TangleGeneral.Continuous

variable {n d l l' r : ℕ} {k k' : Fin d → ℕ}

/-- The tuple of one family of a simplex of bordisms in the times alone. -/
def stableTuple (σ : PBordSimplex 0 n d k l) : StablePBordTuple n d 1 k l :=
  ⟨(σ.I, fun _ ↦ Total.toInf '' σ.M), ⟨⟨0, fun _ ↦ ⟨σ, rfl, rfl⟩⟩,
    fun β β' h ↦ absurd (Subsingleton.elim β β') h⟩⟩

/-- The simplex is determined by its tuple. -/
theorem stableTuple_injective :
    Function.Injective (stableTuple (n := n) (d := d) (k := k) (l := l)) := fun _ _ h ↦
  PBordSimplex.ext (congrArg (fun p ↦ p.1.1) h)
    (Set.image_injective.2 Total.toInf_injective (congrFun (congrArg (fun p ↦ p.1.2) h) 0))

/-- The tuple of a pulled back simplex. -/
theorem stableTuple_spatial (f : Fin (l' + 1) → Fin (l + 1)) (σ : PBordSimplex 0 n d k l) :
    stableTuple (σ.spatial f) = (stableTuple σ).spatial f :=
  Subtype.ext (Prod.ext rfl (funext fun _ ↦ Total.toInf_image_preimage_map f σ.M))

/-- The tuple of a selection of intervals. -/
theorem stableTuple_reindex (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1))
    (σ : PBordSimplex 0 n d k l) : stableTuple (σ.reindex g) = (stableTuple σ).reindex g :=
  Subtype.ext (Prod.ext rfl (funext fun _ ↦ Total.toInf_image_inter σ.M _))

/-- The points of the family of a simplex in the times alone. -/
theorem mem_total_stableTuple {σ : PBordSimplex 0 n d k l}
    {p : Canon.Bordism.Ambient d × ExtSimplex l} :
    p ∈ (stableTuple σ).toFamily.total ↔ p.1.1 = 0 ∧ toEuclid d p.1 ∈ fibre σ.M p.2 := by
  refine mem_iUnion.trans ⟨fun ⟨_, x, hx, hxp⟩ ↦ ?_, fun ⟨h0, hp⟩ ↦ ⟨0, _, hp, ?_⟩⟩
  · have h2 : x.2 = (p.1.2, p.2) := congrArg Prod.snd hxp
    refine ⟨funext fun j ↦ ?_, ?_⟩
    · rw [← congrFun (congrArg Prod.fst hxp) j]
      simp [Total.toInf, extendZero]
    · obtain rfl : x = (fun i ↦ toEuclid d p.1 (Sum.inl i), fun i ↦ toEuclid d p.1 (Sum.inr i),
          p.2) := Prod.ext (Subsingleton.elim _ _) h2
      exact hx
  · refine Prod.ext (funext fun j ↦ ?_) rfl
    simp [h0, Total.toInf, extendZero]

/-- A simplex whose last height vanishes comes from one with one height fewer. -/
theorem exists_toInf_image_eq_of_last (σ : PBordSimplex (r + 1) n d k l)
    (h : ∀ x ∈ σ.M, x.1 (Fin.last r) = 0) :
    ∃ τ : PBordSimplex r n d k l, τ.I = σ.I ∧ Total.toInf '' τ.M = Total.toInf '' σ.M := by
  let up : Total r d l → Total (r + 1) d l := fun y ↦ (Fin.snoc y.1 0, y.2)
  have hup : Continuous up :=
    (Continuous.finSnoc (A := fun _ : Fin (r + 1) ↦ ℝ) continuous_fst continuous_const).prodMk
      continuous_snd
  have hdown : ∀ x ∈ σ.M, up x.dropLast = x := fun x hx ↦ by
    refine Prod.ext (funext fun i ↦ ?_) rfl
    refine Fin.lastCases ?_ (fun i ↦ ?_) i
    · simpa [up] using (h x hx).symm
    · simp [up, Total.dropLast]
  have hdrop : ∀ y, Total.dropLast (up y) = y := fun y ↦
    Prod.ext (funext fun i ↦ by simp [up, Total.dropLast]) rfl
  let M : Set (Total r d l) := up ⁻¹' σ.M
  have hM : σ.M = {x : Total (r + 1) d l | x.dropLast ∈ M ∧ x.1 (Fin.last r) = 0} := by
    ext x
    refine ⟨fun hx ↦ ⟨by show up x.dropLast ∈ σ.M; rwa [hdown x hx], h x hx⟩, ?_⟩
    rintro ⟨hx, hx0⟩
    convert (show up x.dropLast ∈ σ.M from hx)
    refine Prod.ext (funext fun i ↦ ?_) rfl
    refine Fin.lastCases ?_ (fun i ↦ ?_) i
    · simpa [up] using hx0
    · simp [up, Total.dropLast]
  let J : HigherBord.Ambient r d l →L[ℝ] HigherBord.Ambient (r + 1) d l :=
    (ContinuousLinearMap.pi fun i ↦ Fin.lastCases 0 (fun j ↦ ContinuousLinearMap.proj j) i).prodMap
      (ContinuousLinearMap.id ℝ ((Fin d → ℝ) × (Fin (l + 1) → ℝ)))
  have hJ : ∀ y : Total r d l, (up y).toAmbient = J y.toAmbient := fun y ↦ by
    refine Prod.ext (funext fun i ↦ ?_) rfl
    refine Fin.lastCases ?_ (fun i ↦ ?_) i <;> simp [up, J, Total.toAmbient]
  have key : ∀ {G : Type} [AddCommGroup G] [Module ℝ G]
      (p : HigherBord.Ambient r d l →ₗ[ℝ] G) (T : Submodule ℝ G) (y : Total r d l), y ∈ M →
      IsSubmersiveOnAt (n + l) (Total.toAmbient '' σ.M)
        (p.comp (HigherBord.Ambient.dropLast r d l).toLinearMap) T (up y).toAmbient →
      IsSubmersiveOnAt (n + l) (Total.toAmbient '' M) p T y.toAmbient := by
    intro G _ _ p T y hy hsub
    rw [hM, Total.image_dropLast_preimage, hJ] at hsub
    refine IsSubmersiveOnAt.of_preimage_inter_ker (M := Total.toAmbient '' M)
      (HigherBord.Ambient.dropLast r d l)
      (HigherBord.Ambient.lastCoord r d l) J (fun e ↦ ?_) (fun e ↦ ?_)
      (u := (Pi.single (Fin.last r) 1, 0)) ?_ (fun e ↦ ?_) ?_ ⟨y, hy, rfl⟩ hsub
    · refine Prod.ext (funext fun i ↦ ?_) rfl
      simp [J, HigherBord.Ambient.dropLast]
    · simp [J, HigherBord.Ambient.lastCoord]
    · simp [HigherBord.Ambient.lastCoord]
    · refine Prod.ext (funext fun i ↦ ?_) (by simp [J, HigherBord.Ambient.dropLast])
      refine Fin.lastCases ?_ (fun i ↦ ?_) i
      · simp [J, HigherBord.Ambient.lastCoord]
      · simp [J, HigherBord.Ambient.dropLast, HigherBord.Ambient.lastCoord, Fin.castSucc_ne_last]
    · rw [finrank_ambient, finrank_ambient]
      omega
  have hb : Bornology.IsBounded (Prod.fst '' M) := by
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 σ.isBounded
    refine isBounded_iff_forall_norm_le.2 ⟨C, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have hCy := hC _ ⟨up y, hy, rfl⟩
    refine (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans hCy)).2 fun i ↦ ?_
    refine le_trans ?_ hCy
    simpa [up] using norm_le_pi_norm (up y).1 i.castSucc
  have hcl : ∀ y ∈ closure M, y.2 ∈ boxFamily σ.I → y ∈ M := fun y hy hbox ↦
    σ.isClosed _ (map_mem_closure hup hy fun _ h ↦ h) hbox
  refine ⟨⟨σ.I, M, fun y hy ↦ σ.subset_box _ hy, hb, hcl,
    fun K hK hKc ↦ isCompact_inter_preimage_of_isBounded hb hcl hK hKc,
    fun y hy ↦ key (simplexProj r d l) _ y hy (σ.submersion _ hy),
    fun i j y hy h1 h2 ↦ key (cutProj r d l i) _ y hy (σ.cut_submersive i j _ hy h1 h2)⟩, rfl, ?_⟩
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨up y, hy, Prod.ext ?_ rfl⟩
    change extendZero (r + 1) (up y).1 = extendZero r y.1
    rw [extendZero_succ _ (by simp [up])]
    simp [up]
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.dropLast, show up x.dropLast ∈ σ.M by rwa [hdown x hx],
      Prod.ext (extendZero_succ x.1 (h x hx)).symm rfl⟩

/-- A simplex without heights comes from one in the times alone. -/
theorem exists_toInf_image_eq_of_zero (σ : PBordSimplex r n d k l) (h : ∀ x ∈ σ.M, x.1 = 0) :
    ∃ τ : PBordSimplex 0 n d k l, τ.I = σ.I ∧ Total.toInf '' τ.M = Total.toInf '' σ.M := by
  induction r with
  | zero => exact ⟨σ, rfl, rfl⟩
  | succ r ih =>
    obtain ⟨τ, hI, hM⟩ := exists_toInf_image_eq_of_last σ fun x hx ↦ by simp [h x hx]
    obtain ⟨τ₀, hI₀, hM₀⟩ := ih τ fun y hy ↦ by
      obtain ⟨x, hx, hxy⟩ := hM.subset ⟨y, hy, rfl⟩
      refine extendZero_injective r (((congrArg Prod.fst hxy : _).symm).trans ?_)
      funext j
      simp [Total.toInf, extendZero, h x hx]
    exact ⟨τ₀, hI₀.trans hI, hM₀.trans hM⟩

/-- The tuples without heights are those of simplices in the times alone. -/
theorem existsUnique_stableTuple_eq (p : StablePBordTuple n d 1 k l)
    (h : ∀ x ∈ p.1.2 0, x.1 = 0) : ∃! σ, stableTuple σ = p := by
  obtain ⟨r, hr⟩ := p.2.1
  obtain ⟨σ, hI, hM⟩ := hr 0
  obtain ⟨τ, hτI, hτM⟩ := exists_toInf_image_eq_of_zero σ fun x hx ↦ by
    refine extendZero_injective r ((h _ (hM.subset ⟨x, hx, rfl⟩)).trans ?_)
    funext j
    simp [extendZero]
  refine ⟨τ, Subtype.ext (Prod.ext (hτI.trans hI) (funext fun β ↦ ?_)),
    fun τ' hτ' ↦ stableTuple_injective (hτ'.trans ?_)⟩
  · obtain rfl := Subsingleton.elim β 0
    exact hτM.trans hM
  · refine (Subtype.ext (Prod.ext (hτI.trans hI) (funext fun β ↦ ?_))).symm
    obtain rfl := Subsingleton.elim β 0
    exact hτM.trans hM

/-- A fibre of a simplex in the times alone has local equations of its codimension. -/
theorem exists_isLocalEquationAt_fibre {c : ℕ} {k : Fin (c + n) → ℕ}
    (σ : PBordSimplex 0 n (c + n) k l)
    {s : ExtSimplex l} {v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (c + n))} (hv : v ∈ fibre σ.M s) :
    ∃ F : EuclideanSpace ℝ (Fin 0 ⊕ Fin (c + n)) → Fin (0 + c) → ℝ,
      IsLocalEquationAt (modelWithCornersSelf ℝ _) (fibre σ.M s) v F := by
  obtain ⟨F, hF⟩ := Bridge.exists_isLocalEquation_fibre_codim σ (x := (_, _, s)) hv rfl
  refine ⟨F, isLocalEquationAt_self_iff.2 ?_⟩
  convert hF
  ext (i | i)
  · exact i.elim0
  · rfl

/-- The normal plane of a fibre is the complement of the tangent space of the family, read in the
times. -/
theorem gaussPlane_fibre_eq (σ : PBordSimplex 0 n d k l)
    {p : Canon.Bordism.Ambient d × ExtSimplex l} (hp : p ∈ (stableTuple σ).toFamily.total) :
    (StableFraming.self _).gaussPlane (fibre σ.M p.2) (toEuclid d p.1) =
      ((paramTangent (stableTuple σ).toFamily.total p).map (toEuclid d).toLinearMap)ᗮ := by
  obtain ⟨h0, hfib⟩ := mem_total_stableTuple.1 hp
  obtain ⟨β, hβ⟩ := mem_iUnion.1 hp
  let x : Total 0 d l := (0, p.1.2, p.2)
  have hx : x ∈ σ.M := by
    rwa [show x = (fun i ↦ toEuclid d p.1 (Sum.inl i), fun i ↦ toEuclid d p.1 (Sum.inr i), p.2)
      from Prod.ext (Subsingleton.elim _ _) rfl]
  have hpe : paramIncl 0 ((x.1, x.2.1), x.2.2) = p :=
    Prod.ext (Prod.ext (funext fun j ↦ by simp [h0, paramIncl]) rfl) rfl
  have hzero : ∀ q ∈ paramBundle (Total.toInf '' σ.M), ∀ j, 0 ≤ j → q.1.1 j = 0 :=
    fun q hq j hj ↦ eq_zero_of_mem_paramBundle hq hj
  have htan : paramTangent (stableTuple σ).toFamily.total p =
      (verticalSpace σ.M x).map (inclLinear d 0).toLinearMap := by
    refine ((stableTuple σ).toFamily.paramTangent_total hβ).trans ?_
    have h := paramTangent_paramIncl (M := paramBundle (Total.toInf '' σ.M)) hzero
      ((x.1, x.2.1), x.2.2)
    rw [paramIncl_preimage_paramBundle, hpe] at h
    rw [span_tangentConeAt_eq_verticalSpace hx (σ.submersion x hx)] at h
    exact h
  have hcomp : (toEuclid d).toLinearMap.comp (inclLinear d 0).toLinearMap =
      (euclid 0 d).toLinearEquiv.toLinearMap := by
    refine LinearMap.ext fun u ↦ ?_
    change euclid 0 d (projLinear d 0 (inclLinear d 0 u)) = euclid 0 d u
    rw [projLinear_inclLinear]
  have hpt : euclid 0 d (x.1, x.2.1) = toEuclid d p.1 := by
    ext (i | i)
    · exact i.elim0
    · rfl
  rw [StableFraming.gaussPlane_self, htan, ← Submodule.map_comp, hcomp, ← hpt]
  exact congrArg Submodule.orthogonal (Bridge.tangentSpace_fibre_bord σ hx)

end TangleGeneral.Continuous
