# Dec23 合并稿的正文编号

本表按[论文 PDF](../paper/critical_brw_merged-Dec23.pdf)的页码和 [TeX](../paper/critical_brw_merged-Dec23.tex) 的行号排序。定理、命题和引理在每节共用计数器，带括号的公式单独编号。
正文共 8 节，含 2 个定理、5 个命题、12 个引理和 34 个编号公式。停用的轻尾附录及其中两个公式未计入。

右栏列出每项的第一条 Lean 声明。完整论证和其余声明见[逐条核对表](MERGED-MAP.md)。页码与行号仅表示正文范围，证明检查见[验证记录](VERIFICATION-MERGED.md)。
文件摘要、编号和页码见[核对输出](../evidence/scope.tsv)。

|编号|页|TeX 行|标号|源码与首条声明|
|---|---:|---:|---|---|
|定理 1.1|2|247|thm:main|[TeX](../paper/critical_brw_merged-Dec23.tex#L247) · `BRW.main_merged`|
|(1.1)|3|269|eq:unitflow|[TeX](../paper/critical_brw_merged-Dec23.tex#L269) · `BRW.Merged.Network.flux_eq`|
|定理 1.2|3|279|thm:flow|[TeX](../paper/critical_brw_merged-Dec23.tex#L279) · `BRW.flow_merged`|
|引理 2.1|5|352|lem:thomson|[TeX](../paper/critical_brw_merged-Dec23.tex#L352) · `BRW.Merged.Network.connected_flow_criterion`|
|(3.1)|7|444|eq:green|[TeX](../paper/critical_brw_merged-Dec23.tex#L444) · `BRW.Merged.Heat.gaussian_by_halves`|
|(3.2)|7|474|eq:green-convolution|[TeX](../paper/critical_brw_merged-Dec23.tex#L474) · `BRW.Merged.green_convolution`|
|引理 3.1|7|495|lem:volume|[TeX](../paper/critical_brw_merged-Dec23.tex#L495) · `BRW.meanOccupation`|
|(3.3)|8|547|eq:prefix|[TeX](../paper/critical_brw_merged-Dec23.tex#L547) · `BRW.Merged.endpoint_atom`|
|引理 3.2|8|571|lem:local|[TeX](../paper/critical_brw_merged-Dec23.tex#L571) · `BRW.Simplified.realLocalRecord_totalVariation`|
|(3.4)|8|589|eq:density|[TeX](../paper/critical_brw_merged-Dec23.tex#L589) · `BRW.Merged.prefix_density`|
|(4.1)|10|684|eq:leafweight|[TeX](../paper/critical_brw_merged-Dec23.tex#L684) · `BRW.Merged.Star.cutEquiv`|
|引理 4.1|10|750|lem:match|[TeX](../paper/critical_brw_merged-Dec23.tex#L750) · `BRW.Shearer.bondLaw_contains`|
|(4.2)|11|783|eq:condmatch|[TeX](../paper/critical_brw_merged-Dec23.tex#L783) · `BRW.Merged.Star.added_probability`|
|(4.3)|11|821|eq:pairmass|[TeX](../paper/critical_brw_merged-Dec23.tex#L821) · `BRW.Merged.Star.count_bound`|
|命题 4.2|12|842|prop:pair|[TeX](../paper/critical_brw_merged-Dec23.tex#L842) · `BRW.Merged.Star.pairlaw`|
|(4.4)|12|845|eq:pairlaw|[TeX](../paper/critical_brw_merged-Dec23.tex#L845) · `BRW.Merged.Star.pairlaw`|
|命题 4.3|12|877|prop:starcut|[TeX](../paper/critical_brw_merged-Dec23.tex#L877) · `BRW.Merged.Star.endpoint_exchange`|
|(4.5)|12|880|eq:exchange|[TeX](../paper/critical_brw_merged-Dec23.tex#L880) · `BRW.Merged.Star.endpoint_exchange`|
|(4.6)|13|915|eq:conditional|[TeX](../paper/critical_brw_merged-Dec23.tex#L915) · `BRW.Merged.Star.occurrence_probability`|
|(5.1)|13|941|eq:mean-segment|[TeX](../paper/critical_brw_merged-Dec23.tex#L941) · `BRW.Merged.Star.Regular.mean_eq`|
|引理 5.1|13|952|lem:segment|[TeX](../paper/critical_brw_merged-Dec23.tex#L952) · `BRW.Merged.Network.segment`|
|(5.2)|13|956|eq:sandwich|[TeX](../paper/critical_brw_merged-Dec23.tex#L956) · `BRW.Merged.Network.segment`|
|(5.3)|13|962|eq:pairing|[TeX](../paper/critical_brw_merged-Dec23.tex#L962) · `BRW.Merged.Network.pairing`|
|(5.4)|14|972|eq:middle|[TeX](../paper/critical_brw_merged-Dec23.tex#L972) · `BRW.Merged.Star.Regular.middle`|
|引理 5.2|14|993|lem:radius|[TeX](../paper/critical_brw_merged-Dec23.tex#L993) · `BRW.Ord.survival_radius`|
|引理 5.3|14|1031|lem:mass|[TeX](../paper/critical_brw_merged-Dec23.tex#L1031) · `BRW.Ord.cube_hit_mass`|
|命题 5.4|15|1069|cor:energy|[TeX](../paper/critical_brw_merged-Dec23.tex#L1069) · `BRW.Merged.Star.endpoint_energy`|
|(5.5)|15|1071|eq:starcut|[TeX](../paper/critical_brw_merged-Dec23.tex#L1071) · `BRW.Merged.Star.endpoint_energy`|
|(6.1)|15|1109|eq:direct|[TeX](../paper/critical_brw_merged-Dec23.tex#L1109) · `BRW.Merged.direct_cs`|
|(6.2)|16|1140|eq:shift|[TeX](../paper/critical_brw_merged-Dec23.tex#L1140) · `BRW.Simplified.shiftHeight`|
|(6.3)|16|1198|eq:row|[TeX](../paper/critical_brw_merged-Dec23.tex#L1198) · `BRW.Simplified.meanRoutedCrossing_le_use`|
|(6.4)|16|1216|eq:column|[TeX](../paper/critical_brw_merged-Dec23.tex#L1216) · `BRW.Merged.route_support`|
|(6.5)|17|1232|eq:displaced|[TeX](../paper/critical_brw_merged-Dec23.tex#L1232) · `BRW.Simplified.conditionalSpineFlow_eq_displacedCurrent`|
|引理 6.1|17|1251|lem:point|[TeX](../paper/critical_brw_merged-Dec23.tex#L1251) · `BRW.Merged.point_visits`|
|(6.6)|17|1257|eq:gg|[TeX](../paper/critical_brw_merged-Dec23.tex#L1257) · `BRW.Ord.green_square_le`|
|引理 6.2|17|1282|lem:hole|[TeX](../paper/critical_brw_merged-Dec23.tex#L1282) · `BRW.Simplified.MissingBondTail`|
|(6.7)|17|1285|eq:hole|[TeX](../paper/critical_brw_merged-Dec23.tex#L1285) · `BRW.Simplified.forestHoleTail`|
|(6.8)|17|1301|eq:round|[TeX](../paper/critical_brw_merged-Dec23.tex#L1301) · `BRW.Simplified.bondHit_lower`|
|命题 6.3|18|1372|prop:unit-energy|[TeX](../paper/critical_brw_merged-Dec23.tex#L1372) · `BRW.Merged.energy_in_shell`|
|(6.9)|18|1374|eq:balance|[TeX](../paper/critical_brw_merged-Dec23.tex#L1374) · `BRW.Merged.shell_large`|
|(6.10)|18|1386|eq:walkmom|[TeX](../paper/critical_brw_merged-Dec23.tex#L1386) · `BRW.Merged.walk_moments`|
|(6.11)|18|1393|eq:visit-k|[TeX](../paper/critical_brw_merged-Dec23.tex#L1393) · `BRW.Merged.conditional_visits`|
|引理 7.1|20|1523|lem:transfer|[TeX](../paper/critical_brw_merged-Dec23.tex#L1523) · `BRW.Merged.gammaNet`|
|(7.1)|20|1558|eq:w|[TeX](../paper/critical_brw_merged-Dec23.tex#L1558) · `BRW.Simplified.Dimer.weight`|
|引理 7.2|21|1579|lem:coeff|[TeX](../paper/critical_brw_merged-Dec23.tex#L1579) · `BRW.Simplified.Dimer.coefficients`|
|(7.2)|21|1581|eq:expansion|[TeX](../paper/critical_brw_merged-Dec23.tex#L1581) · `BRW.Simplified.Dimer.coefficients_of_deletion`|
|(7.3)|21|1587|eq:deletion|[TeX](../paper/critical_brw_merged-Dec23.tex#L1587) · `BRW.Simplified.Dimer.rooted_deletion`|
|命题 7.3|22|1677|prop:uniform|[TeX](../paper/critical_brw_merged-Dec23.tex#L1677) · `BRW.Simplified.Dimer.infinite_ray_exchange`|
|(7.4)|22|1679|eq:uniform|[TeX](../paper/critical_brw_merged-Dec23.tex#L1679) · `BRW.Simplified.Dimer.infinite_ray_exchange`|
|(7.5)|22|1700|eq:product|[TeX](../paper/critical_brw_merged-Dec23.tex#L1700) · `BRW.Merged.Ports.product`|
|(8.1)|24|1842|eq:diverge|[TeX](../paper/critical_brw_merged-Dec23.tex#L1842) · `BRW.Merged.Uniform.series_diverges`|
|(8.2)|24|1859|eq:contact|[TeX](../paper/critical_brw_merged-Dec23.tex#L1859) · `BRW.Merged.boundary_le_contacts`|
|引理 8.1|24|1888|lem:contacts|[TeX](../paper/critical_brw_merged-Dec23.tex#L1888) · `BRW.Merged.Contact.real_block_tail`|
