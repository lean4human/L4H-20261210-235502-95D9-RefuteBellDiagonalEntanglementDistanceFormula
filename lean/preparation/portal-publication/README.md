# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Refute the proposed concurrence formula for Bell-diagonal entanglement distance

## Original statement

    For a two-qubit Bell-diagonal state, let $p=(p_0,p_1,p_2,p_3)$ be its Bell weights, $\rho_{\mathrm{BD}}(p)$ its density matrix, and $c(p)$ its concurrence. The authors reported numerical evidence that their mixed-state entanglement distance $E$ satisfies
    $$E\bigl(\rho_{\mathrm{BD}}(p)\bigr)=2c(p)^2$$
    for every Bell probability vector. Refute this proposed identity by showing that there is an admissible $p$ for which the equality fails.

## Source or original work

    Arthur Vesperini, Ghofrane Bel-Hadj-Aissa and Roberto Franzosi, Entanglement and Quantum Correlation Measures from a Minimum Distance Principle, arXiv:2205.07143v2 (2022). Applications, Bell diagonal states, page 4, after equation 25, and Figure 2 on page 5. Equations 17–22 give the distance definitions. The journal version appeared in Scientific Reports 13, 2852 (2023), DOI 10.1038/s41598-023-29438-7.

## Definitions and assumptions

    The Bell weights satisfy $p_\alpha\ge0$ and $\sum_{\alpha=0}^3p_\alpha=1$. The state and concurrence are defined by the four Bell vectors in the order below.
    
    $$
    \begin{aligned}
    \psi_0&=(|00\rangle+|11\rangle)/\sqrt2, &
    \psi_1&=(|00\rangle-|11\rangle)/\sqrt2,\\
    \psi_2&=(|01\rangle+|10\rangle)/\sqrt2, &
    \psi_3&=(|01\rangle-|10\rangle)/\sqrt2,\\
    \rho_{\mathrm{BD}}(p)&=\sum_{\alpha=0}^{3}p_\alpha|\psi_\alpha\rangle\langle\psi_\alpha|, &
    c(p)&=\max\bigl(0,\,2\max_{0\le\alpha\le3}p_\alpha-1\bigr).
    \end{aligned}
    $$
    
    For site $\mu\in\{0,1\}$, let $\sigma_i^{(\mu)}$ be the Pauli matrix $\sigma_i$ on that site and the identity on the other. Define the site quantum correlation distance by
    
    $$
    \begin{aligned}
    H_\mu(n)&=\sum_{i\in\{x,y,z\}} n_i\sigma_i^{(\mu)},\\
    C_\mu(\sigma)&=\operatorname{Re}\operatorname{tr}(\sigma^2)
    -\sup_{\substack{n\in\mathbb R^3\\\lVert n\rVert_2=1}}
       \operatorname{Re}\operatorname{tr}\bigl(\sigma H_\mu(n)\sigma H_\mu(n)\bigr).
    \end{aligned}
    $$
    
    The outer infimum ranges over all finite ensembles of any size $k\ge1$ with $w_j\ge0$, $\sum_j w_j=1$, and positive semidefinite trace-one matrices $\rho_j$ satisfying $\rho=\sum_j w_j\rho_j$. In each site's inner infimum, each component has its own rotation $U_j^{(\mu)}$, obtained by placing $U_j\in\mathrm{SU}(2)$ on site $\mu$ and the identity on the other.
    
    $$
    \begin{aligned}
    \sigma_\mu(U)&=\sum_{j=1}^k w_j\,U_j^{(\mu)}\rho_j(U_j^{(\mu)})^\dagger,\\
    E(\rho)&=\inf_{\{(w_j,\rho_j)\}_{j=1}^k}\;
      \sum_{\mu=0}^1 \inf_{(U_1,\ldots,U_k)\in\mathrm{SU}(2)^k}
          C_\mu\bigl(\sigma_\mu(U)\bigr).
    \end{aligned}
    $$
    
    The two-site sum uses the site indexing of equations 17–19 and the normalization in Figures 2 and 3. The printed sum in equation 22 starts at site 1.
