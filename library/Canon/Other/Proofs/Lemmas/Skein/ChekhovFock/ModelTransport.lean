import Canon.Other.Proofs.Lemmas.Skein.ChekhovFock.CoordinateAssembly
import Canon.Other.Proofs.Lemmas.Skein.ChekhovFock.ExchangeRules

/-!
# Transporting coordinate changes from a model

Two gluings agree along a bijection of their edges when some bijection of the faces matches the
sides up to rotation. Then their skew fields are isomorphic generator to generator, and diagonal
exchanges and their coordinate changes correspond. So a family of model states with identifications
of their skew fields with one algebra gives such identifications for all ideal triangulations, as
soon as each triangulation agrees with a state.

## Main definitions

* `Canon.TriangleGluing.Agrees`, `Canon.TriangleGluing.Agrees.fractionEquiv`

## Main results

* `Canon.TriangleGluing.Agrees.isDiagonalExchangeMap`
* `Canon.IdealTriangulation.exists_potential_of_model`
-/

noncomputable section

namespace Canon

namespace TriangleGluing

open BasedQuantumTorus

variable {E E' E₁ E₁' F F' F₁ F₁' : Type*}

/-- The gluings `G` and `H` agree along `β`: some bijection of the faces matches the sides of each
face, renamed by `β`, with those of its partner, up to rotation. -/
def Agrees (G : TriangleGluing E F) (H : TriangleGluing E₁ F₁) (β : E ≃ E₁) : Prop :=
  ∃ π : F ≃ F₁, ∀ f, IsRotation (fun n => β (G.side f n)) (H.side (π f))

namespace Agrees

variable {G : TriangleGluing E F} {H : TriangleGluing E₁ F₁} {β : E ≃ E₁}
variable {G' : TriangleGluing E' F'} {H' : TriangleGluing E₁' F₁'} {β' : E' ≃ E₁'}

/-- Agreement is symmetric. -/
theorem symm (h : Agrees G H β) : Agrees H G β.symm := by
  obtain ⟨π, hπ⟩ := h
  refine ⟨π.symm, fun g => ?_⟩
  obtain ⟨d, hd⟩ := hπ (π.symm g)
  refine ⟨-d, fun n => ?_⟩
  have := hd (n + -d)
  simp only [π.apply_symm_apply] at this
  rw [show n + -d + d = n by abel] at this
  exact β.symm_apply_eq.2 this.symm

/-- Agreeing gluings have the same adjacency numbers. -/
theorem skewAdjacency_eq [Finite F] (h : Agrees G H β) (a b : E) :
    H.skewAdjacency (β a) (β b) = G.skewAdjacency a b := by
  classical
  obtain ⟨π, hπ⟩ := h
  have := Fintype.ofFinite F
  have := Fintype.ofEquiv F π
  rw [skewAdjacency_eq_sum, skewAdjacency_eq_sum, ← π.sum_comp]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [← faceSkew_congr (hπ f)]
  simp [faceSkew]

/-- Agreeing gluings have the same interior edges. -/
theorem mem_interiorEdges_iff [Fintype E] [Fintype E₁] [Finite F] (h : Agrees G H β) (a : E) :
    β a ∈ H.interiorEdges ↔ a ∈ G.interiorEdges := by
  classical
  obtain ⟨π, hπ⟩ := h
  have := Fintype.ofFinite F
  have := Fintype.ofEquiv F π
  rw [TriangleGluing.mem_interiorEdges_iff, TriangleGluing.mem_interiorEdges_iff, IsInteriorEdge,
    IsInteriorEdge, incidences, incidences, ncard_eq_sum_faceIncidence, ncard_eq_sum_faceIncidence,
    ← π.sum_comp]
  refine Eq.congr_left (Finset.sum_congr rfl fun f _ => ?_)
  rw [← faceIncidence_congr (hπ f)]
  simp [faceIncidence]

/-- A face read in the agreeing gluing. -/
theorem isRotation_image {α α₁ : Type*} {β : α ≃ α₁} {s : Fin 3 → α} {t : Fin 3 → α₁} {x y z : α}
    (h : IsRotation (fun n => β (s n)) t) (hs : IsRotation s ![x, y, z]) :
    IsRotation t ![β x, β y, β z] := by
  obtain ⟨d, hd⟩ := h
  obtain ⟨c, hc⟩ := hs
  refine ⟨c - d, fun n => ?_⟩
  have := hd (n - d)
  simp only [sub_add_cancel] at this
  rw [← this, hc, show n - d + c = n + (c - d) by abel]
  generalize n + (c - d) = x'
  fin_cases x' <;> rfl

/-- Squares correspond. -/
theorem isSquare (h : Agrees G H β) {i j k l m : E} (hsq : G.IsSquare i j k l m) :
    H.IsSquare (β i) (β j) (β k) (β l) (β m) := by
  obtain ⟨π, hπ⟩ := h
  obtain ⟨T₁, T₂, hne, h₁, h₂⟩ := hsq
  exact ⟨π T₁, π T₂, π.injective.ne hne, isRotation_image (hπ T₁) h₁,
    isRotation_image (hπ T₂) h₂⟩

/-- Diagonal exchanges correspond. -/
theorem isFlip (h : Agrees G H β) (h' : Agrees G' H' β') {e : E₁' ≃ E₁} {eG : E' ≃ E}
    (he : ∀ a, β (eG a) = e (β' a)) {i : E} (hf : H.IsFlip (H'.relabel e) (β i)) :
    G.IsFlip (G'.relabel eG) i := by
  obtain ⟨j, k, l, m, T₁, T₂, π₁, hne, r₁, r₂, r₁', r₂', hr⟩ := hf
  obtain ⟨τ, hτ⟩ := h.symm
  obtain ⟨τ', hτ'⟩ := h'.symm
  have hback : ∀ g, IsRotation (fun n => β.symm ((H'.relabel e).side g n))
      ((G'.relabel eG).side (τ' g)) := fun g => by
    obtain ⟨d, hd⟩ := hτ' g
    refine ⟨d, fun n => ?_⟩
    show β.symm (e (H'.side g n)) = eG (G'.side (τ' g) (n + d))
    rw [← hd n, β.symm_apply_eq, he, β'.apply_symm_apply]
  refine ⟨β.symm j, β.symm k, β.symm l, β.symm m, τ T₁, τ T₂, τ.symm.trans (π₁.trans τ'),
    τ.injective.ne hne, ?_, ?_, ?_, ?_, fun f hf₁ hf₂ => ?_⟩
  · simpa using isRotation_image (hτ T₁) r₁
  · simpa using isRotation_image (hτ T₂) r₂
  · simpa using isRotation_image (hback (π₁ T₁)) r₁'
  · simpa using isRotation_image (hback (π₁ T₂)) r₂'
  · obtain ⟨g, rfl⟩ := τ.surjective f
    obtain ⟨d, hd⟩ := hτ g
    obtain ⟨c, hc⟩ := hr g (fun e => hf₁ (congrArg τ e)) fun e => hf₂ (congrArg τ e)
    obtain ⟨b, hb⟩ := hback (π₁ g)
    refine ⟨-b + c + d, fun n => ?_⟩
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    have := hb (n + -b)
    dsimp only at this hd
    rw [show n + -b + b = n by abel] at this
    rw [← this, hc, hd]
    congr 1
    abel

variable [Fintype E] [DecidableEq E] [Fintype E₁] [DecidableEq E₁]
variable [Fintype E'] [DecidableEq E'] [Fintype E₁'] [DecidableEq E₁']
variable {R : Type*} [CommRing R] [IsDomain R] {q : Rˣ}

/-- Equal matrices give the same skew field. -/
def fractionRingCongr (q : Rˣ) {L L' : Matrix E₁ E₁ ℤ} (e : L = L') :
    FractionRing q L ≃ₐ[R] FractionRing q L' := by
  subst e
  exact AlgEquiv.refl

/-- The isomorphism of equal matrices keeps the generators. -/
theorem fractionRingCongr_gen {L L' : Matrix E₁ E₁ ℤ} (e : L = L') (b : E₁) :
    fractionRingCongr (R := R) q e (toFractionRing q L (gen q L b)) =
      toFractionRing q L' (gen q L' b) := by
  subst e
  rfl

/-- The isomorphism of the skew fields of agreeing gluings, generator to generator. -/
def fractionEquiv [Finite F] (h : Agrees G H β) (q : Rˣ) :
    FractionRing q G.skewAdjacency ≃ₐ[R] FractionRing q H.skewAdjacency :=
  have hM : (G.relabel β).skewAdjacency = H.skewAdjacency := Matrix.ext fun a b => by
    rw [skewAdjacency_relabel, ← h.skewAdjacency_eq, β.apply_symm_apply, β.apply_symm_apply]
  (G.relabelEquiv q β).trans (fractionRingCongr q hM)

/-- The isomorphism sends the variable of an edge to the variable of its partner. -/
theorem fractionEquiv_gen [Finite F] (h : Agrees G H β) (a : E) :
    h.fractionEquiv q (G.fractionGen q a) = H.fractionGen q (β a) := by
  rw [fractionEquiv, AlgEquiv.trans_apply, relabelEquiv_fractionGen]
  exact fractionRingCongr_gen _ _

/-- A map that obeys the exchange rule in the model obeys it in the agreeing gluings. -/
theorem isDiagonalExchangeMap [Finite F] [Finite F'] (h : Agrees G H β) (h' : Agrees G' H' β')
    {e : E₁' ≃ E₁} {eG : E' ≃ E} (he : ∀ a, β (eG a) = e (β' a)) {i : E}
    {Φ : FractionRing q H'.skewAdjacency →ₐ[R] FractionRing q H.skewAdjacency}
    (hΦ : IsDiagonalExchangeMap H H' q e (β i) Φ) :
    IsDiagonalExchangeMap G G' q eG i
      ((h.fractionEquiv q).symm.toAlgHom.comp (Φ.comp (h'.fractionEquiv q).toAlgHom)) := by
  set ι := (h.fractionEquiv q).symm.toAlgHom
  set χ := ι.comp (Φ.comp (h'.fractionEquiv q).toAlgHom)
  have hι : ∀ a, ι (H.fractionGen q (β a)) = G.fractionGen q a := fun a => by
    rw [← h.fractionEquiv_gen (q := q) a]
    exact (h.fractionEquiv q).symm_apply_apply _
  have hy : ∀ a, χ (G'.fractionGen q (eG.symm a)) = ι (Φ (H'.fractionGen q (e.symm (β a)))) :=
    fun a => by
      have : e.symm (β a) = β' (eG.symm a) := by
        rw [e.symm_apply_eq, ← he, eG.apply_symm_apply]
      rw [this, ← h'.fractionEquiv_gen (q := q)]
      rfl
  refine ⟨h.isFlip h' he hΦ.1, fun j k l m hsq => ?_⟩
  obtain ⟨a, b, c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈⟩ := hΦ.2 _ _ _ _ (h.isSquare hsq)
  simp only [ne_eq, β.injective.eq_iff] at a b c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈
  refine ⟨?_, fun g h₀ hj hk hl hm => ?_, fun n₁ n₂ n₃ n₄ n₅ n₆ => ?_, fun e₁ e₂ => ?_,
    fun e₁ e₂ => ?_, fun e₁ e₂ => ?_, fun e₁ e₂ => ?_, fun e₁ e₂ => ?_, fun e₁ e₂ => ?_,
    fun e₁ e₂ => ?_⟩
  · simp [hy, a, hι]
  · simp [hy, b (β g) (by simpa using h₀) (by simpa using hj) (by simpa using hk)
      (by simpa using hl) (by simpa using hm), hι]
  · obtain ⟨p₁, p₂, p₃, p₄⟩ := c₁ n₁ n₂ n₃ n₄ n₅ n₆
    simp [hy, p₁, p₂, p₃, p₄, hι]
  · obtain ⟨p₁, p₂, p₃⟩ := c₂ e₁ e₂
    simp [hy, p₁, p₂, p₃, hι]
  · obtain ⟨p₁, p₂, p₃⟩ := c₃ e₁ e₂
    simp [hy, p₁, p₂, p₃, hι]
  · obtain ⟨p₁, p₂⟩ := c₄ e₁ e₂
    simp [hy, p₁, p₂, hι]
  · obtain ⟨p₁, p₂⟩ := c₅ e₁ e₂
    simp [hy, p₁, p₂, hι]
  · obtain ⟨p₁, p₂, p₃⟩ := c₆ e₁ e₂
    simp [hy, p₁, p₂, p₃, hι]
  · obtain ⟨p₁, p₂, p₃⟩ := c₇ e₁ e₂
    simp [hy, p₁, p₂, p₃, hι]
  · obtain ⟨p₁, p₂⟩ := c₈ e₁ e₂
    simp [hy, p₁, p₂, hι]

/-- The isomorphism carries the subfield of the interior edges onto that of the partner. -/
theorem map_range_innerInclusion [Finite F] (h : Agrees G H β) {u v : Rˣ} (huv : v = u⁻¹) :
    (G.innerInclusion huv).range.map (h.fractionEquiv v).toAlgHom =
      (H.innerInclusion huv).range :=
  map_range_innerInclusion_of_map_gen huv (h.fractionEquiv v).toAlgHom β h.mem_interiorEdges_iff
    fun a _ => h.fractionEquiv_gen a

end Agrees

/-- Along an exchange that respects identifications with one algebra the images of the subfields of
the interior edges agree. -/
theorem IsDiagonalExchangeMap.map_range_innerInclusion_eq [Fintype E] [DecidableEq E] [Fintype E']
    [DecidableEq E'] [Finite F] {R : Type*} [CommRing R] [IsDomain R] {u v : Rˣ}
    {A : Type*} [Semiring A] [Algebra R A] {G : TriangleGluing E F} {G' : TriangleGluing E' F'}
    {e : E' ≃ E} {i : E}
    {Φ : FractionRing v G'.skewAdjacency →ₐ[R] FractionRing v G.skewAdjacency}
    (hΦ : IsDiagonalExchangeMap G G' v e i Φ) (huv : v = u⁻¹)
    {ψ : FractionRing v G.skewAdjacency →ₐ[R] A} {ψ' : FractionRing v G'.skewAdjacency →ₐ[R] A}
    (hψ : ∀ x, ψ' x = ψ (Φ x)) :
    (G'.innerInclusion huv).range.map ψ' = (G.innerInclusion huv).range.map ψ := by
  rw [show ψ' = ψ.comp Φ from AlgHom.ext hψ, ← Subalgebra.map_map,
    hΦ.map_range_innerInclusion huv]

end TriangleGluing

namespace IdealTriangulation

open BasedQuantumTorus TriangleGluing

variable {S : MarkedSurface} {V : Type*} {E F : V → Type*} [∀ v, Fintype (E v)]
  [∀ v, DecidableEq (E v)]
variable {R : Type} [CommRing R] [IsDomain R] {A : Type*} [Semiring A] [Algebra R A]

/-- From identifications of the skew fields of model states with one algebra, and for each
triangulation a state that agrees with it such that re-indexings name the same edges and diagonal
exchanges are exchanges of states respected by the identifications, there are identifications for
all triangulations, compatible with re-indexings and exchanges; each carries the subfield of the
interior edges to the image of that of the state. -/
theorem exists_potential_of_model {q : Rˣ} (gl : ∀ v, TriangleGluing (E v) (F v))
    (Ψ : ∀ v, FractionRing q (gl v).skewAdjacency ≃ₐ[R] A)
    (st : IdealTriangulation S → V) (β : ∀ T, Fin T.numEdges ≃ E (st T))
    (hagree : ∀ T, Agrees T.gluing (gl (st T)) (β T))
    (hre : ∀ (T T' : IdealTriangulation S) (σ : Fin T'.numEdges ≃ Fin T.numEdges),
      IsReindexing T T' σ → ∀ a,
        (⟨st T', β T' a⟩ : Σ v, E v) = ⟨st T, β T (σ a)⟩)
    (hflip : ∀ (T T' : IdealTriangulation S) (i : Fin T.numEdges)
      (h : T'.numEdges = T.numEdges), IsFlip T T' i →
        ∃ (e : E (st T') ≃ E (st T))
          (Φ : FractionRing q (gl (st T')).skewAdjacency →ₐ[R]
            FractionRing q (gl (st T)).skewAdjacency),
          (∀ a, β T (finCongr h a) = e (β T' a)) ∧
            IsDiagonalExchangeMap (gl (st T)) (gl (st T')) q e (β T i) Φ ∧
              ∀ x, Ψ (st T') x = Ψ (st T) (Φ x)) :
    ∃ Θ : ∀ T : IdealTriangulation S, FractionRing q T.gluing.skewAdjacency ≃ₐ[R] A,
      (∀ (T T' : IdealTriangulation S) (σ : Fin T'.numEdges ≃ Fin T.numEdges),
        IsReindexing T T' σ →
          ∀ a, Θ T' (T'.gluing.fractionGen q a) = Θ T (T.gluing.fractionGen q (σ a))) ∧
      (∀ (T T' : IdealTriangulation S) (i : Fin T.numEdges) (h : T'.numEdges = T.numEdges),
        IsFlip T T' i →
          IsDiagonalExchangeMap T.gluing T'.gluing q (finCongr h) i (compare Θ T T').toAlgHom) ∧
      ∀ {u : Rˣ} (huv : q = u⁻¹) (T : IdealTriangulation S),
        (T.gluing.innerInclusion huv).range.map (Θ T).toAlgHom =
          ((gl (st T)).innerInclusion huv).range.map (Ψ (st T)).toAlgHom := by
  refine ⟨fun T => ((hagree T).fractionEquiv q).trans (Ψ (st T)), fun T T' σ hσ a => ?_,
    fun T T' i h hf => ?_, fun {u} huv T => ?_⟩
  · simp only [AlgEquiv.trans_apply, Agrees.fractionEquiv_gen]
    exact congrArg (fun p : Σ v, E v => Ψ p.1 ((gl p.1).fractionGen q p.2)) (hre T T' σ hσ a)
  · obtain ⟨e, Φ, he, hΦ, hΨ⟩ := hflip T T' i h hf
    convert (hagree T).isDiagonalExchangeMap (hagree T') (eG := finCongr h) he hΦ using 1
    ext x
    simp [compare, hΨ]
  · rw [← (hagree T).map_range_innerInclusion huv, Subalgebra.map_map]
    rfl

end IdealTriangulation

end Canon

end
