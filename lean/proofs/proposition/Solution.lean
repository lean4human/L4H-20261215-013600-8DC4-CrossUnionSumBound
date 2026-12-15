import Target

theorem e8dc4_disj {n : ℕ} (F G : Family n)
    (h : ∀ A ∈ F, ∀ B ∈ G, A ∪ B ≠ Finset.univ) : Disjoint (F.image compl) G := by
  rw [Finset.disjoint_left]
  intro B hB hBG
  obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hB
  exact h A hA Aᶜ hBG (Finset.union_compl A)

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn F G hF hG h
  have hdisj := e8dc4_disj F G h
  have hcard : (F.image compl).card = F.card :=
    Finset.card_image_of_injective _ compl_injective
  have hle := Finset.card_le_univ (F.image compl ∪ G)
  rw [Finset.card_union_of_disjoint hdisj, hcard, Fintype.card_finset, Fintype.card_fin] at hle
  refine ⟨hle, ?_⟩
  intro heq
  have huniv : F.image compl ∪ G = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_union_of_disjoint hdisj, hcard, Fintype.card_finset, Fintype.card_fin, heq]
  obtain ⟨A, hA, hmax⟩ := Finset.exists_max_image F Finset.card hF
  obtain ⟨B0, hB0⟩ := hG
  have hAne : A ≠ Finset.univ := by
    intro hA'
    apply h A hA B0 hB0
    rw [hA']
    exact Finset.eq_univ_of_forall fun y => Finset.mem_union_left _ (Finset.mem_univ y)
  obtain ⟨x, hx⟩ : ∃ x, x ∉ A := by
    by_contra hc
    exact hAne (Finset.eq_univ_of_forall fun y => by
      by_contra hy
      exact hc ⟨y, hy⟩)
  have hB : (insert x A)ᶜ ∈ G := by
    have hm : (insert x A)ᶜ ∈ F.image compl ∪ G := by rw [huniv]; exact Finset.mem_univ _
    rcases Finset.mem_union.mp hm with hm | hm
    · obtain ⟨A', hA', hA'eq⟩ := Finset.mem_image.mp hm
      have hA'x : A' = insert x A := compl_injective hA'eq
      have h1 := hmax A' hA'
      rw [hA'x, Finset.card_insert_of_notMem hx] at h1
      omega
    · exact hm
  refine ⟨A, hA, (insert x A)ᶜ, hB, ?_⟩
  have hU : A ∪ (insert x A)ᶜ = ({x} : Finset (Fin n))ᶜ := by
    ext y
    simp only [Finset.mem_union, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (hy | hy)
      · rintro rfl; exact hx hy
      · exact fun hyx => hy (Or.inl hyx)
    · intro hyx
      by_cases hyA : y ∈ A
      · exact Or.inl hyA
      · exact Or.inr (fun hc => hc.elim hyx hyA)
  rw [hU, Finset.card_compl, Finset.card_singleton, Fintype.card_fin]
  omega
