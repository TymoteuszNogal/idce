(() => {
  'use strict';

  // 1. Mobile navigation toggle
  const navToggle = document.querySelector('.nav-toggle');
  const siteNav = document.getElementById('glowna-nawigacja');

  if (navToggle && siteNav) {
    navToggle.addEventListener('click', () => {
      const isOpen = siteNav.classList.toggle('is-open');
      navToggle.setAttribute('aria-expanded', String(isOpen));
      navToggle.setAttribute(
        'aria-label',
        isOpen ? 'Zamknij menu nawigacji' : 'Otwórz menu nawigacji'
      );
    });

    siteNav.querySelectorAll('a').forEach((link) => {
      link.addEventListener('click', () => {
        if (siteNav.classList.contains('is-open')) {
          siteNav.classList.remove('is-open');
          navToggle.setAttribute('aria-expanded', 'false');
          navToggle.setAttribute('aria-label', 'Otwórz menu nawigacji');
        }
      });
    });
  }

  // 2. Highlight active section link in navigation
  const navLinks = siteNav ? Array.from(siteNav.querySelectorAll('a[href^="#"]')) : [];
  const sections = navLinks
    .map((link) => document.querySelector(link.getAttribute('href')))
    .filter(Boolean);

  if (sections.length > 0 && 'IntersectionObserver' in window) {
    const observer = new IntersectionObserver(
      (entries) => {
        entries.forEach((entry) => {
          if (!entry.isIntersecting) return;
          const id = `#${entry.target.id}`;
          navLinks.forEach((link) => {
            if (link.getAttribute('href') === id) {
              link.setAttribute('aria-current', 'true');
            } else {
              link.removeAttribute('aria-current');
            }
          });
        });
      },
      { rootMargin: '-25% 0px -65% 0px' }
    );

    sections.forEach((section) => observer.observe(section));
  }

  // 3. Progressive-enhancement filters and live search
  const filterGroups = document.querySelectorAll('[data-filter-group]');

  filterGroups.forEach((group) => {
    const groupName = group.getAttribute('data-filter-group');
    const target = document.querySelector(`[data-filter-target="${groupName}"]`);
    if (!target) return;

    const items = Array.from(target.children);
    const buttons = Array.from(group.querySelectorAll('button[data-filter]'));
    const searchInput = group.querySelector(`[data-filter-search="${groupName}"]`);
    const countEl = group.querySelector(`[data-filter-count="${groupName}"]`);

    let activeCategory = 'all';
    let query = '';

    const applyFilter = () => {
      let visible = 0;

      items.forEach((item) => {
        const category = item.getAttribute('data-category') || '';
        const matchesCategory = activeCategory === 'all' || category === activeCategory;
        const text = (item.textContent || '').toLowerCase();
        const matchesQuery = query === '' || text.includes(query);

        const show = matchesCategory && matchesQuery;
        item.classList.toggle('is-filtered-out', !show);
        if (show) visible += 1;
      });

      if (countEl) {
        countEl.textContent = `Wyświetlono ${visible} z ${items.length}`;
      }
    };

    buttons.forEach((btn) => {
      btn.addEventListener('click', () => {
        activeCategory = btn.getAttribute('data-filter') || 'all';
        buttons.forEach((other) => {
          other.setAttribute('aria-pressed', String(other === btn));
        });
        applyFilter();
      });
    });

    if (searchInput) {
      searchInput.addEventListener('input', () => {
        query = searchInput.value.trim().toLowerCase();
        applyFilter();
      });
    }

    applyFilter();
  });

  // 4. Accessible native dialog lightbox for SVG figures
  const lightbox = document.getElementById('lightbox');
  const lightboxImg = document.getElementById('lightbox-img');
  const lightboxTitle = document.getElementById('lightbox-tytul');
  const lightboxCaption = document.getElementById('lightbox-caption');
  const lightboxClose = lightbox ? lightbox.querySelector('.lightbox-close') : null;
  let lastTrigger = null;

  const closeLightbox = () => {
    if (!lightbox || !lightbox.open) return;
    lightbox.close();
  };

  if (lightbox && lightboxImg && lightboxTitle && lightboxCaption) {
    document.querySelectorAll('[data-lightbox-src]').forEach((btn) => {
      btn.addEventListener('click', () => {
        const src = btn.getAttribute('data-lightbox-src') || '';
        const title = btn.getAttribute('data-lightbox-title') || 'Podgląd ryciny';
        const caption = btn.getAttribute('data-lightbox-caption') || '';
        const sourceImg = btn.closest('.figure-frame')?.querySelector('img');

        lastTrigger = btn;
        lightboxImg.src = src;
        lightboxImg.alt = sourceImg?.alt || title;
        lightboxTitle.textContent = title;
        lightboxCaption.textContent = caption;

        if (typeof window.renderMathInElement === 'function') {
          window.renderMathInElement(lightboxCaption, {
            delimiters: [
              { left: '$$', right: '$$', display: true },
              { left: '$', right: '$', display: false }
            ],
            throwOnError: false,
            strict: 'ignore'
          });
        }

        if (typeof lightbox.showModal === 'function') {
          lightbox.showModal();
        }
      });
    });

    if (lightboxClose) {
      lightboxClose.addEventListener('click', closeLightbox);
    }

    lightbox.addEventListener('click', (event) => {
      if (event.target === lightbox) {
        closeLightbox();
      }
    });

    lightbox.addEventListener('close', () => {
      lightboxImg.removeAttribute('src');
      lightboxImg.alt = '';
      if (lastTrigger) {
        lastTrigger.focus();
        lastTrigger = null;
      }
    });
  }

  // 5. Render math locally with KaTeX auto-render
  const initKaTeX = () => {
    if (typeof window.renderMathInElement !== 'function') return;
    window.renderMathInElement(document.body, {
      delimiters: [
        { left: '$$', right: '$$', display: true },
        { left: '$', right: '$', display: false }
      ],
      throwOnError: false,
      strict: 'ignore'
    });
  };

  if (document.readyState === 'loading') {
    document.addEventListener('DOMContentLoaded', initKaTeX);
  } else {
    initKaTeX();
  }
})();
